-- | QuickCheck properties for both tasks, checked against the oracle and table
-- builder in "Builder".
module Properties (properties) where

import Data.List (nub)
import Data.Maybe (maybeToList)
import qualified Data.Map.Strict as Map
import Reductio.Check
import Reductio.Connective
import Reductio.Feedback (Location (..), describe, locate, sentence)
import Reductio.Formula
import Reductio.Layout
import Reductio.RandomTask (randomTask)
import System.Random (mkStdGen)
import Builder
import Notation (cellsOf, problemsOf)
import Test.QuickCheck

properties :: [(String, Property)]
properties =
  [ ("printing then parsing gives the task back", printedTasksParseBack)
  , ("the builder's verdicts match the oracle", builderAgreesWithOracle)
  , ("correct tables are accepted", correctTablesAreAccepted)
  , ("lines in reverse order are still accepted", reversedLinesAreAccepted)
  , ("accepted tables have the true verdict", acceptedVerdictsAreTrue)
  , ("an accepted open line is a real counterexample or model", acceptedOpenLinesAreReal)
  , ("a changed written cell is pointed at", changedCellIsPointedAt)
  , ("a wrong value with ✗ can't fake a closed-line verdict", crossedWrongValueIsRejected)
  , ("random tasks are well made", randomTasksAreWellMade)
  ]

printedTasksParseBack :: Property
printedTasksParseBack =
  forAll genTask $ \task ->
    counterexample (renderTask task) (parseTask (renderTask task) === Right task)

builderAgreesWithOracle :: Property
builderAgreesWithOracle =
  forAll genTask $ \task ->
    forAll genStrategy $ \strategy ->
      attemptVerdict (correctTable strategy task) === trueVerdict task

correctTablesAreAccepted :: Property
correctTablesAreAccepted =
  forAll genTask $ \task ->
    forAll genStrategy $ \strategy ->
      let table = correctTable strategy task
       in counterexample (showTable table) (check table === Accepted)

reversedLinesAreAccepted :: Property
reversedLinesAreAccepted =
  forAll genTask $ \task ->
    forAll genStrategy $ \strategy ->
      let table = correctTable strategy task
          reversed = table {attemptLines = reverse (attemptLines table)}
       in counterexample (showTable reversed) (check reversed === Accepted)

-- | Soundness: however a correct table is changed, an accepted verdict is true.
acceptedVerdictsAreTrue :: Property
acceptedVerdictsAreTrue =
  forAll genTask $ \task ->
    forAll genStrategy $ \strategy ->
      forAll (mutate (correctTable strategy task)) $ \table ->
        counterexample (showTable table) $ case check table of
          Accepted -> attemptVerdict table === trueVerdict task
          Rejected _ -> property True

-- | Soundness of 'Open': however a correct table is changed, an accepted 'Open'
-- has a line that is a real counterexample or model.
acceptedOpenLinesAreReal :: Property
acceptedOpenLinesAreReal =
  forAll genTask $ \task ->
    forAll genStrategy $ \strategy ->
      forAll (mutate (correctTable strategy task)) $ \table ->
        counterexample (showTable table) $ case (check table, attemptVerdict table) of
          (Accepted, Open) -> property (any (showsAssignment task) (attemptLines table))
          _ -> property True

-- | A changed cell is rejected with a problem there, unless the table is still
-- correct.
changedCellIsPointedAt :: Property
changedCellIsPointedAt =
  forAll genTask $ \task ->
    forAll genStrategy $ \strategy ->
      let table = correctTable strategy task
       in forAll (elements (zip [1 ..] (attemptLines table))) $ \(number, Line entries) ->
            forAll (elements (cellsOf task)) $ \cell ->
              case Map.lookup cell entries of
                Just (Entry (Just (Chosen _)) _) -> discard
                current -> forAll (changedValue current) $ \value ->
                  let crossed = maybe False entryCrossed current
                      changed = Line (Map.insert cell (Entry (Just (Written value)) crossed) entries)
                      table' = table {attemptLines = replaceAt number changed (attemptLines table)}
                   in counterexample (showTable table') $ case check table' of
                        Accepted -> attemptVerdict table' === trueVerdict task
                        Rejected problems -> property (any (pointsAt number cell) problems)
  where
    changedValue (Just (Entry (Just mark) _)) = pure (not (markValue mark))
    changedValue _ = elements [True, False]

-- | Fake contradictions: a wrong value with a ✗ on the open line can't make
-- 'Closed' pass.
crossedWrongValueIsRejected :: Property
crossedWrongValueIsRejected =
  forAll (genTask `suchThat` (\task -> trueVerdict task == Open)) $ \task ->
    forAll genStrategy $ \strategy ->
      let table = correctTable strategy task
          lines' = attemptLines table
          number = length lines'
       in case reverse lines' of
            [] -> property False
            Line entries : _ -> forAll (elements (cellsOf task)) $ \cell ->
              let wrong = case Map.lookup cell entries of
                    Just (Entry (Just mark) _) -> [not (markValue mark)]
                    _ -> [True, False]
               in conjoin
                    [ let changed = Line (Map.insert cell (Entry (Just (Written value)) True) entries)
                          table' = table {attemptVerdict = Closed, attemptLines = replaceAt number changed lines'}
                       in counterexample (showTable table') (check table' =/= Accepted)
                    | value <- wrong
                    ]

-- | Every promise in 'randomTask''s comment but the even split of verdicts,
-- which holds by construction.
randomTasksAreWellMade :: Property
randomTasksAreWellMade =
  forAll arbitrary $ \seed ->
    let task = randomTask (mkStdGen seed)
        formulas = map snd (statements task)
        letters = nub [letter | formula <- formulas, Symbol _ (Just (Variable letter)) <- formulaSymbols formula]
        statementsAsPromised = case task of
          Validity argument -> length (premises argument) `elem` [2, 3] && trueVerdict (Consistency (premises argument)) == Open
          Consistency members -> length members `elem` [3, 4]
     in counterexample (renderTask task) $
          conjoin
            [ counterexample "statements" statementsAsPromised
            , counterexample "letters" (letters `elem` ["AB", "ABC", "ABCD"])
            , counterexample "columns" (length (columns task) `elem` [7 .. 12])
            , counterexample "statements without a binary connective" (length [formula | formula <- formulas, null [c | Binary c _ _ <- subformulas formula]] <= 1)
            , counterexample "a repeated statement" (nub formulas == formulas)
            , counterexample "an idle part" (not (any idle (concatMap subformulas formulas)))
            ]
  where
    idle formula = constant || any sameAsFormula (parts formula)
      where
        rows = sequence [[(letter, True), (letter, False)] | letter <- variables formula]
        constant = length (nub [valueIn formula row | row <- rows]) == 1
        sameAsFormula part = all (\row -> valueIn part row == valueIn formula row) rows
    valueIn formula row = evaluate (\letter -> (letter, True) `elem` row) formula

------------------------------------------------------------------------------
-- Generators and helpers

genFormula :: Int -> Gen Formula
genFormula depth
  | depth <= 0 = letter
  | otherwise =
      frequency
        [ (3, letter)
        , (2, Unary Not <$> genFormula (depth - 1))
        , (5, Binary <$> elements [minBound .. maxBound] <*> genFormula (depth - 1) <*> genFormula (depth - 1))
        ]
  where
    letter = Variable <$> elements "ABC"

-- | An argument with up to three premises, or a set of one to three statements.
genTask :: Gen Task
genTask = do
  depth <- choose (1, 3)
  oneof
    [ do
        count <- choose (0, 3)
        Validity <$> (Argument <$> vectorOf count (genFormula depth) <*> genFormula depth)
    , do
        count <- choose (1, 3)
        Consistency <$> vectorOf count (genFormula depth)
    ]

genStrategy :: Gen Strategy
genStrategy = elements [minBound .. maxBound]

-- | One to three random changes: a cell, the verdict, or a dropped or repeated line.
mutate :: Attempt -> Gen Attempt
mutate table = do
  count <- choose (1, 3)
  go count table
  where
    go 0 t = pure t
    go n t = changeOnce t >>= go (n - 1 :: Int)
    changeOnce t =
      oneof
        [ pure t {attemptVerdict = if attemptVerdict t == Closed then Open else Closed}
        , dropLine t
        , repeatLine t
        , changeEntry t
        ]
    dropLine t = case attemptLines t of
      [] -> pure t
      ls -> do
        i <- choose (1, length ls)
        pure t {attemptLines = [l | (j, l) <- zip [1 ..] ls, j /= i]}
    repeatLine t = case attemptLines t of
      [] -> pure t
      ls -> do
        l <- elements ls
        pure t {attemptLines = ls ++ [l]}
    changeEntry t = case attemptLines t of
      [] -> pure t
      ls -> do
        i <- choose (1, length ls)
        cell <- elements (cellsOf (attemptTask t))
        mark <- elements [Nothing, Just (Written True), Just (Written False), Just (Chosen True), Just (Chosen False)]
        crossed <- arbitrary
        let edit (Line entries) = Line (Map.insert cell (Entry mark crossed) entries)
        pure t {attemptLines = [if j == i then edit l else l | (j, l) <- zip [1 ..] ls]}

-- | Whether the line is a real counterexample or model: no ✗, one value per
-- letter, every assumption met, every value on the line true of the letters. A
-- blank letter that is a whole statement takes its assumed value.
showsAssignment :: Task -> Line -> Bool
showsAssignment task (Line entries) =
  not (any entryCrossed (Map.elems entries))
    && all (\letter -> length (valuesOf letter) == 1) letters
    && and [evaluate (\letter -> valuesOf letter == [True]) formula == wanted | (formula, wanted) <- assumed task]
    && and [evaluate (\letter -> valuesOf letter == [True]) (cellFormula cell) == markValue mark | (cell, Entry (Just mark) _) <- Map.toList entries]
  where
    letters = nub (concatMap variables [formula | (formula, _) <- assumed task])
    valuesOf letter = case nub [markValue mark | (cell, Entry (Just mark) _) <- Map.toList entries, cellFormula cell == Variable letter] of
      [] -> nub [wanted | (Variable other, wanted) <- assumed task, other == letter]
      written -> written

replaceAt :: Int -> a -> [a] -> [a]
replaceAt number new xs = [if i == number then new else x | (i, x) <- zip [1 ..] xs]

-- | Whether the problem is about that cell of that line.
pointsAt :: Int -> Cell -> Problem -> Bool
pointsAt number cell problem = locate problem == InCell number cell

-- | The table in test notation, then what the checker says about it.
showTable :: Attempt -> String
showTable table =
  unlines $
    [row pad (pad . columnText) ++ "   (" ++ show (attemptVerdict table) ++ ")"]
      ++ [row (const (pad "")) (tokenFor line) | line <- attemptLines table]
      ++ map (("  " ++) . sentence . describe task) (problemsOf (check table))
  where
    task = attemptTask table
    -- A separator gets a slot of its own: its text in the header, blank in a line.
    row separatorSlot columnSlot =
      unwords (concat [map separatorSlot (maybeToList (columnSeparator column)) ++ [columnSlot column] | column <- columns task])
    tokenFor (Line entries) column = pad $ case columnCell column >>= (`Map.lookup` entries) of
      Nothing -> if columnCell column == Nothing then " " else "."
      Just (Entry mark crossed) -> maybe "." markToken mark ++ (if crossed then "x" else "")
    markToken (Written True) = "T"
    markToken (Written False) = "F"
    markToken (Chosen True) = "t"
    markToken (Chosen False) = "f"
    pad text = take 3 (text ++ "   ")
