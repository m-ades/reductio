-- | Builds correct tables and finds the true verdict by brute force. Neither
-- uses the checker's engine, so tests can use both as oracles.
module Builder
  ( Strategy (..)
  , correctTable
  , trueVerdict
  , assumed
  ) where

import Data.List (nub, sort)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (listToMaybe)
import Reductio.Check
import Reductio.Connective
import Reductio.Formula
import Reductio.Layout
import Notation (cellsOf)

-- | What a line branches on when nothing is forced.
data Strategy
  = -- | The first unset letter, alphabetically.
    BranchOnLetters
  | -- | The first unset formula, in printed order.
    BranchOnFirstUnknown
  deriving (Eq, Show, Enum, Bounded)

-- | A correct table: every line if all close, else lines through the first open one.
correctTable :: Strategy -> Task -> Attempt
correctTable strategy task = Attempt task verdict (map (writeLine task) leaves)
  where
    allLeaves = explore strategy task []
    leaves = takeThrough isOpen allLeaves
    verdict = if any isOpen leaves then Open else Closed
    isOpen leaf = leafContradiction leaf == Nothing

-- | The verdict a full truth table gives: 'Open' if some assignment meets every assumption.
trueVerdict :: Task -> Verdict
trueVerdict task = if any holds assignments then Open else Closed
  where
    assignments = sequence [[(letter, True), (letter, False)] | letter <- lettersOf task]
    holds assignment = and [evaluate (value assignment) formula == wanted | (formula, wanted) <- assumed task]
    value assignment letter = (letter, True) `elem` assignment

-- | What every line assumes, written apart from the checker.
assumed :: Task -> [(Formula, Bool)]
assumed (Validity argument) =
  [(premise, True) | premise <- premises argument] ++ [(conclusion argument, False)]
assumed (Consistency members) = [(member, True) | member <- members]

-- | The task's letters, once each, in alphabetical order.
lettersOf :: Task -> [Char]
lettersOf task = sort (nub (concatMap variables [formula | (formula, _) <- assumed task]))

-- | A finished line: what it knows, its choices in order, and its contradiction.
data Leaf = Leaf
  { leafKnown :: Map Formula Bool
  , leafChoices :: [Formula]
  , leafContradiction :: Maybe Formula
  }

explore :: Strategy -> Task -> [(Formula, Bool)] -> [Leaf]
explore strategy task choices = case clashingGiven of
  Just formula -> [Leaf start (map fst choices) (Just formula)]
  Nothing -> case propagate compounds start of
    Left (known, formula) -> [Leaf known (map fst choices) (Just formula)]
    Right known -> case nextUnknown known of
      Nothing -> [Leaf known (map fst choices) Nothing]
      Just formula ->
        explore strategy task (choices ++ [(formula, True)])
          ++ explore strategy task (choices ++ [(formula, False)])
  where
    clashingGiven = listToMaybe [formula | (formula, value) <- givens, (formula, not value) `elem` givens]
    givens = assumed task ++ choices
    start = foldl (\known (formula, value) -> Map.insertWith (\_ old -> old) formula value known) Map.empty givens
    printed = nub [cellFormula cell | cell <- cellsOf task]
    compounds = [formula | formula <- printed, not (isVariable formula)]
    nextUnknown known = case strategy of
      BranchOnLetters -> listToMaybe [Variable v | v <- lettersOf task, Map.notMember (Variable v) known]
      BranchOnFirstUnknown -> listToMaybe [formula | formula <- printed, Map.notMember formula known]

isVariable :: Formula -> Bool
isVariable (Variable _) = True
isVariable _ = False

-- | Fills in every value the compounds' truth-table rows agree on. If a compound
-- has no matching row, it names a formula whose value the others rule out.
propagate :: [Formula] -> Map Formula Bool -> Either (Map Formula Bool, Formula) (Map Formula Bool)
propagate compounds known = case listToMaybe (concatMap moves compounds) of
  Nothing -> Right known
  Just (Left formula) -> Left (known, formula)
  Just (Right (formula, value)) -> propagate compounds (Map.insert formula value known)
  where
    moves compound
      | null matching = [Left (clash compound)]
      | otherwise =
          [ Right (place, value)
          | place <- nub (map fst (concat (rows compound)))
          , Map.notMember place known
          , [value] <- [nub [v | row <- matching, (f, v) <- row, f == place]]
          ]
      where
        matching = filter (fits known) (rows compound)
    fits facts row = and [maybe True (== v) (Map.lookup f facts) | (f, v) <- row]
    clash compound = case ruledOut compound of
      place : _ -> place
      [] -> compound
    ruledOut compound =
      [ place
      | (place, Just value) <- [(f, Map.lookup f known) | f <- nub (map fst (concat (rows compound)))]
      , let candidates = filter (fits (Map.delete place known)) (rows compound)
      , not (null candidates)
      , all (\row -> (place, not value) `elem` row) candidates
      ]

-- | A compound's truth-table rows: its value, then its parts'. A repeated part
-- gets one value.
rows :: Formula -> [[(Formula, Bool)]]
rows (Variable _) = []
rows formula@(Unary c part) = [[(formula, applyUnary c x), (part, x)] | x <- [True, False]]
rows formula@(Binary c left right) =
  [ [(formula, applyBinary c x y), (left, x), (right, y)]
  | x <- [True, False]
  , y <- [True, False]
  , left /= right || x == y
  ]

-- | The leaf as a line. Known values fill every cell. Choices and the ✗ go on
-- their formula's first cell.
writeLine :: Task -> Leaf -> Line
writeLine task leaf = Line (Map.fromList (concatMap entryFor cells))
  where
    cells = cellsOf task
    firstCell formula = listToMaybe [cell | cell <- cells, cellFormula cell == formula]
    choiceCells = [cell | formula <- leafChoices leaf, Just cell <- [firstCell formula]]
    crossCell = leafContradiction leaf >>= firstCell
    entryFor cell = case Map.lookup (cellFormula cell) (leafKnown leaf) of
      Nothing -> []
      Just value -> [(cell, Entry (Just (markFor cell value)) (crossCell == Just cell))]
    markFor cell value = if cell `elem` choiceCells then Chosen value else Written value

-- | The elements through the first that passes the test.
takeThrough :: (a -> Bool) -> [a] -> [a]
takeThrough _ [] = []
takeThrough test (x : xs) = if test x then [x] else x : takeThrough test xs
