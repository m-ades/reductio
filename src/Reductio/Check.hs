{-|
  Checks an indirect truth table. Every line assumes the premises T and the
  conclusion F, or every statement T. The user works out what that forces,
  tries a value where nothing more follows, and marks ✗ where a line
  contradicts itself. An open line with every letter set shows invalid or
  consistent. Closed lines that cover every case show valid or inconsistent.

  A correct table writes only forced values, puts each ✗ under a value at a
  real contradiction, and gives a verdict its lines support. Only the Tasks
  section tells the two tasks apart.
-}
module Reductio.Check
  ( Verdict (..)
  , verdictName
  , assumptionsName
  , Mark (..)
  , markValue
  , Entry (..)
  , Line (..)
  , Attempt (..)
  , Result (..)
  , Problem (..)
  , check
  , truthTableVerdict
  ) where

import Data.List (nub, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isJust, isNothing)
import qualified Data.List.NonEmpty as NonEmpty
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Reductio.Forcing
import Reductio.Formula
import Reductio.Layout

-- | The user's verdict: every line closes, or a line stays open.
-- 'verdictName' names it for the task.
data Verdict = Closed | Open
  deriving (Eq, Show)

-- | A value in a cell: worked out, or a trial value.
data Mark = Written Bool | Chosen Bool
  deriving (Eq, Show)

-- | One cell's contents: maybe a value, maybe a ✗.
data Entry = Entry
  { entryMark :: Maybe Mark
  , entryCrossed :: Bool
  }
  deriving (Eq, Show)

-- | A table line. Missing cells are blank. An empty line is skipped but numbered.
newtype Line = Line (Map Cell Entry)
  deriving (Eq, Show)

-- | A table and its verdict. Its cells must come from 'columns' of its task.
data Attempt = Attempt
  { attemptTask :: Task
  , attemptVerdict :: Verdict
  , attemptLines :: [Line]
  }
  deriving (Eq, Show)

-- | Accepted, or every problem found: line by line, then the verdict's.
data Result = Accepted | Rejected (NonEmpty Problem)
  deriving (Eq, Show)

-- | Something wrong with an attempt. Lines count from 1.
data Problem
  = -- | Nothing on the line forces this value.
    NotForced Int Cell Bool
  | -- | The value contradicts what the line assumes.
    AgainstAssumption Int Cell Bool
  | -- | The ✗ sits where the line doesn't contradict itself. Reported only
    -- if its values agree as written or nothing else on the line is wrong.
    CrossWithoutContradiction Int Cell
  | -- | The ✗ sits on a blank cell.
    CrossWithoutValue Int Cell
  | -- | The line contradicts itself here, and no ✗ marks a contradiction.
    UnmarkedContradiction Int Cell
  | -- | The verdict is 'Closed', but this line has no ✗.
    NotClosed Int
  | -- | The verdict is 'Closed', but no line covers the letters having these
    -- values. A letter left out may have either.
    MissingCase (Map Char Bool)
  | -- | The verdict is 'Open', but this line gives the letter no value.
    MissingValue Int Char
  | -- | The verdict is 'Open', but this line's letters don't give the statement
    -- its assumed value.
    AssumptionFails Int Statement Bool
  | -- | The verdict is 'Open', but every line has a ✗.
    NoOpenLine
  | -- | The table has no lines.
    NoLines
  deriving (Eq, Show)

-- | Checks an attempt. The same attempt always gets the same result.
check :: Attempt -> Result
check attempt = case problems of
  [] -> Accepted
  first : rest -> Rejected (first :| rest)
  where
    task = attemptTask attempt
    checks =
      [ checkLine task number entries
      | (number, Line entries) <- zip [1 ..] (attemptLines attempt)
      , not (Map.null entries)
      ]
    problems
      | null checks = [NoLines]
      | otherwise = concatMap checkProblems checks ++ verdictProblems task (attemptVerdict attempt) checks

------------------------------------------------------------------------------
-- Tasks

-- | The value every line assumes for the statement.
assumedValue :: Statement -> Bool
assumedValue (Premise _) = True
assumedValue Conclusion = False
assumedValue (Member _) = True

-- | What every line assumes, in words that follow "set": "the premises true
-- and the conclusion false".
assumptionsName :: Task -> String
assumptionsName (Validity _) = "the premises true and the conclusion false"
assumptionsName (Consistency _) = "every statement true"

-- | The verdict's name in the task.
verdictName :: Task -> Verdict -> String
verdictName (Validity _) Closed = "Valid"
verdictName (Validity _) Open = "Invalid"
verdictName (Consistency _) Closed = "Inconsistent"
verdictName (Consistency _) Open = "Consistent"

------------------------------------------------------------------------------
-- Lines

-- | What checking found on one line.
data LineCheck = LineCheck
  { checkNumber :: Int
  , checkProblems :: [Problem]
  -- ^ Problems in the line's cells.
  , checkClosed :: Bool
  -- ^ Whether the line has a ✗.
  , checkChoices :: [Fact]
  -- ^ The line's trial values, in table order.
  , checkRowProblems :: [Problem]
  -- ^ Why the line's letters aren't a row that meets its assumptions and
  -- choices. Empty if they are.
  }

-- | Checks one line by its run with the fewest problems, so work order never
-- matters.
checkLine :: Task -> Int -> Map Cell Entry -> LineCheck
checkLine task number entries =
  LineCheck
    { checkNumber = number
    , checkProblems = NonEmpty.head (NonEmpty.sortWith length (fmap problemsOn runs))
    , checkClosed = closed
    , checkChoices = choices
    , checkRowProblems = rowProblems
    }
  where
    filled = Map.toList entries
    closed = or [crossed | (_, Entry _ crossed) <- filled]
    chosen =
      [ (cell, value)
      | (cell, Entry (Just (Chosen value)) _) <- filled
      , not (againstAssumption (cellFormula cell) value) -- reported, not followed
      ]
    choices = [Fact (cellFormula cell) value | (cell, value) <- chosen]
    givens = assumptions task ++ choices
    -- Runs keep to the user's values. A ✗ cell is left out: it may show a
    -- contradiction's second side.
    guards = [Fact (cellFormula cell) value | (cell, Entry (Just (Written value)) False) <- filled]
    runs = follow (Givens givens) (Guards guards)
    problemsOn run = concat [cellProblems run unmarked cell ++ crossProblems cell | cell <- filled]
      where
        unmarked = unmarkedContradictions run
        otherProblems = concatMap (cellProblems run unmarked) filled
        -- A ✗ whose values clash as written is right as written. The wrong
        -- value that made the clash is reported instead.
        crossProblems (cell, Entry mark crossed) =
          [ CrossWithoutContradiction number cell
          | crossed
          , Just value <- [markValue <$> mark]
          , not (contradicted run cell)
          , null otherProblems || not (clashesAsWritten cell value)
          ]
    marksContradiction run = or [contradicted run cell | (cell, Entry _ True) <- filled]
    contradicted run cell = isJust (runContradiction (cellFormula cell) run)
    -- The values written at the cell's connective, and at the one it is part
    -- of in its statement, give its formula the other value.
    clashesAsWritten cell value = or [runContradiction formula run == Just (not value) | run <- NonEmpty.toList asWritten]
      where
        formula = cellFormula cell
        asWritten = follow (Givens (Fact formula value : nearby)) (Guards [])
        statementFormulas = maybe [] subformulas (lookup (cellStatement cell) (statements task))
        wholes = [whole | whole <- statementFormulas, formula `elem` parts whole] -- a letter's other statements show their own clashes
        neighbours = formula : parts formula ++ wholes ++ concatMap parts wholes
        written = [Fact (cellFormula other) (markValue mark) | (other, Entry (Just mark) _) <- filled, other /= cell]
        nearby = [fact | fact@(Fact near _) <- assumptions task ++ written, near `elem` neighbours]
    {-
      The written cells to flag when no ✗ marks a contradiction. With a ✗
      elsewhere, every contradiction. Without one, the values written on a
      second side, or else the values that clash as written. An unfinished
      line may hide others in its blank cells.
    -}
    unmarkedContradictions run
      | marksContradiction run = []
      | closed = map fst contradictions
      | null secondSides = [cell | (cell, value) <- contradictions, clashesAsWritten cell value]
      | otherwise = secondSides
      where
        contradictions = [(cell, markValue mark) | (cell, Entry (Just mark) _) <- filled, contradicted run cell]
        secondSides = [cell | (cell, value) <- contradictions, runValue (cellFormula cell) run /= Just value]
    cellProblems run unmarked (cell, Entry mark crossed) =
      maybe [] (markProblems run cell) mark
        ++ [CrossWithoutValue number cell | crossed, isNothing mark] -- else a ✗ alone closes any line whose assumptions clash
        ++ [UnmarkedContradiction number cell | cell `elem` unmarked]
    markProblems run cell mark
      | Chosen _ <- mark, againstAssumption formula value = [AgainstAssumption number cell value] -- the assumption leaves no case to choose
      | runValue formula run == Just value = []
      | runContradiction formula run == Just value = []
      | againstAssumption formula value = [AgainstAssumption number cell value]
      | otherwise = [NotForced number cell value]
      where
        value = markValue mark
        formula = cellFormula cell
    againstAssumption formula value = (not value) `elem` assumed && value `notElem` assumed
      where
        assumed = assumedValues task formula
    -- Written values follow from the givens, so the letters need only meet those.
    rowProblems =
      [MissingValue number letter | letter <- taskLetters task, null (letterValues letter)]
        ++ [ AssumptionFails number statement (assumedValue statement)
           | (statement, formula) <- statements task
           , valueUnder letterValue formula /= Just (assumedValue statement)
           ]
        ++ [ UnmarkedContradiction number cell
           | (cell, value) <- chosen
           , valueUnder letterValue (cellFormula cell) /= Just value
           ]
    -- A letter that is a whole statement keeps its assumed value when blank.
    letterValues letter = case nub [markValue mark | (cell, Entry (Just mark) _) <- filled, cellFormula cell == Variable letter] of
      [] -> assumedValues task (Variable letter)
      written -> written
    letterValue letter = case letterValues letter of
      [value] -> Just value
      _ -> Nothing -- two values count as none

-- | The mark's value, written or chosen.
markValue :: Mark -> Bool
markValue (Written value) = value
markValue (Chosen value) = value

-- | What every line assumes: each statement with its assumed value.
assumptions :: Task -> [Fact]
assumptions task = [Fact formula (assumedValue statement) | (statement, formula) <- statements task]

-- | The values the assumptions give the formula. A formula that is a premise
-- and the conclusion gets both.
assumedValues :: Task -> Formula -> [Bool]
assumedValues task formula = nub [value | Fact assumed value <- assumptions task, assumed == formula]

------------------------------------------------------------------------------
-- Verdict

-- | Whether the lines support the verdict.
verdictProblems :: Task -> Verdict -> [LineCheck] -> [Problem]
verdictProblems task Closed checks =
  [NotClosed (checkNumber line) | line <- checks, not (checkClosed line)]
    ++ maybe [] pure (missingCase task checks)
verdictProblems _ Open checks
  | any isOpen unclosed = []
  | otherwise = case unclosed of
      [] -> [NoOpenLine]
      line : _ -> take 1 (checkRowProblems line)
  where
    unclosed = [line | line <- checks, not (checkClosed line)]
    isOpen line = null (checkProblems line) && null (checkRowProblems line)

-- | The verdict a full truth table gives: 'Open' when some row gives every
-- statement its assumed value, 'Closed' when none does.
truthTableVerdict :: Task -> Verdict
truthTableVerdict task
  | any meetsAssumptions (letterAssignments task) = Open
  | otherwise = Closed
  where
    meetsAssumptions assignment = all (holdsUnder assignment) (assumptions task)

-- | The first assignment no line covers, without the letters whose other value
-- no line covers either. A line covers an assignment when each choice agrees
-- with it or is forced by the assumptions and the choices that agree.
missingCase :: Task -> [LineCheck] -> Maybe Problem
missingCase task checks = case filter uncovered assignments of
  [] -> Nothing
  gap : _ -> Just (MissingCase (foldl widen gap (taskLetters task)))
  where
    assignments = letterAssignments task
    uncovered assignment = not (any (covers assignment) checks)
    widen missing letter
      | all uncovered [assignment | assignment <- assignments, wider `Map.isSubmapOf` assignment] = wider
      | otherwise = missing
      where
        wider = Map.delete letter missing
    covers assignment line = all (\choice -> holdsUnder assignment choice || forces (Givens (assumptions task ++ agreeing)) choice) choices
      where
        choices = checkChoices line
        agreeing = filter (holdsUnder assignment) choices

-- | The task's letters, once each, in alphabetical order.
taskLetters :: Task -> [Char]
taskLetters task = sort (nub [letter | (_, formula) <- statements task, letter <- variables formula])

-- | Every assignment of values to the task's letters, one per truth table
-- row: letters alphabetical, T before F.
letterAssignments :: Task -> [Map Char Bool]
letterAssignments task = map Map.fromList (sequence [[(letter, True), (letter, False)] | letter <- taskLetters task])

holdsUnder :: Map Char Bool -> Fact -> Bool
holdsUnder assignment (Fact formula value) = evaluate (\letter -> Map.lookup letter assignment == Just True) formula == value
