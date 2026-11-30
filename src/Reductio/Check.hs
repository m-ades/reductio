{-|
  Checks an indirect truth table. Every line assumes the premises T and the
  conclusion F, or every statement T. The user works out what that forces,
  branches where nothing more follows, and marks ✗ where a line contradicts
  itself. An open line with every letter set shows invalid or consistent.
  Closed lines that cover every case show valid or inconsistent.

  A correct table writes only forced values, puts each ✗ under a value at a
  real contradiction, and gives a verdict its lines support. Only the Tasks
  section tells the two tasks apart.
-}
module Reductio.Check
  ( Verdict (..)
  , verdictName
  , Mark (..)
  , markValue
  , Entry (..)
  , Line (..)
  , Attempt (..)
  , Result (..)
  , Problem (..)
  , check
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

-- | A value in a cell: worked out, or chosen as a branch.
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
  | -- | The ✗ sits where the line doesn't contradict itself.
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

-- | The verdict's name in the task.
verdictName :: Task -> Verdict -> String
verdictName (Validity _) Closed = "valid"
verdictName (Validity _) Open = "invalid"
verdictName (Consistency _) Closed = "inconsistent"
verdictName (Consistency _) Open = "consistent"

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
  -- ^ The line's branch choices, in table order.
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
    problemsOn run = concatMap (cellProblems run (marksContradiction run)) filled
    marksContradiction run = or [contradicted run cell | (cell, Entry _ True) <- filled]
    contradicted run cell = isJust (runContradiction (cellFormula cell) run)
    -- Flag an unmarked contradiction only where the user wrote its second
    -- value or put a ✗ elsewhere. An unfinished line may hide others.
    cellProblems run marked (cell, Entry mark crossed) =
      maybe [] (markProblems run cell) mark
        ++ [CrossWithoutValue number cell | crossed, isNothing mark] -- else a ✗ alone closes any line whose assumptions clash
        ++ [CrossWithoutContradiction number cell | crossed, isJust mark, not (contradicted run cell)]
        ++ [ UnmarkedContradiction number cell
           | not marked
           , Just value <- [markValue <$> mark]
           , contradicted run cell
           , closed || runValue (cellFormula cell) run /= Just value
           ]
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

-- | The first assignment no line covers, without the letters whose other value
-- no line covers either. A line covers an assignment when each choice agrees
-- with it or is forced by the assumptions and the choices that agree.
missingCase :: Task -> [LineCheck] -> Maybe Problem
missingCase task checks = case filter uncovered assignments of
  [] -> Nothing
  gap : _ -> Just (MissingCase (foldl widen gap (taskLetters task)))
  where
    assignments = map Map.fromList (sequence [[(letter, True), (letter, False)] | letter <- taskLetters task])
    uncovered assignment = not (any (covers assignment) checks)
    widen missing letter
      | all uncovered [assignment | assignment <- assignments, wider `Map.isSubmapOf` assignment] = wider
      | otherwise = missing
      where
        wider = Map.delete letter missing
    covers assignment line = all (\choice -> holds choice || forces (Givens (assumptions task ++ agreeing)) choice) choices
      where
        choices = checkChoices line
        holds (Fact formula value) = evaluate (\letter -> Map.lookup letter assignment == Just True) formula == value
        agreeing = filter holds choices

-- | The task's letters, once each, in alphabetical order.
taskLetters :: Task -> [Char]
taskLetters task = sort (nub [letter | (_, formula) <- statements task, letter <- variables formula])
