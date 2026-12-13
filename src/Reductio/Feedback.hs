-- | Problems in words and places. The words name the line, statement, and
-- symbol, as in "Line 1, premise 2, ∨: F isn't forced by anything."
module Reductio.Feedback
  ( Description (..)
  , describe
  , sentence
  , cellName
  , Location (..)
  , locate
  ) where

import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import Reductio.Check
import Reductio.Formula
import Reductio.Layout

-- | A problem in words: one sentence that opens with where the problem is.
data Description = Description
  { placeName :: String
    -- ^ The words that open the sentence and name the place, such as
    -- "Line 1, premise 2, ∨" or "Line 1". Empty for a problem with the
    -- verdict or the table as a whole.
  , reason :: String -- ^ The rest of the sentence, which says what's wrong: ": F isn't forced by anything."
  }

-- | Where the problem is in a table for the task, and what's wrong.
describe :: Task -> Problem -> Description
describe task problem = case problem of
  NotForced line cell value -> at (cellName line cell) (truth value ++ " isn't forced by anything.")
  AgainstAssumption line cell value ->
    at (cellName line cell) (sameAs cell ++ "every line must set " ++ assumptionsName task ++ ", so write " ++ truth (not value) ++ " here.")
  CrossWithoutContradiction line cell -> at (cellName line cell) "✗ marked, but nothing forces a clash here."
  CrossWithoutValue line cell -> at (cellName line cell) "✗ marked on a blank cell, so write a value here."
  UnmarkedContradiction line cell -> at (cellName line cell) "the line contradicts itself here, so mark it with ✗."
  NotClosed line -> Description (lineName line) " has no ✗, so it doesn't end in a contradiction."
  MissingCase missing
    | Map.null missing -> unplaced "No line covers any case."
    | otherwise -> unplaced ("No line covers the case " ++ intercalate ", " [[letter] ++ " = " ++ truth value | (letter, value) <- Map.toList missing] ++ ".")
  MissingValue line letter -> at (lineName line) ([letter] ++ " has no value.")
  AssumptionFails line statement value ->
    at (lineName line ++ ", " ++ statementName statement) ("the letter values don't make it " ++ truth value ++ ".")
  NoOpenLine -> unplaced "Every line has a ✗, but this verdict needs a line without one."
  NoLines -> unplaced "The table has no lines yet."
  where
    at name rest = Description name (": " ++ rest)
    unplaced whole = Description "" whole
    -- Names the statement the cell's formula is, when it isn't the cell's own: "B is the conclusion, and ".
    sameAs cell = case [statement | (statement, formula) <- statements task, formula == cellFormula cell] of
      matches | cellStatement cell `elem` matches -> ""
      statement : _ -> renderFormula (cellFormula cell) ++ " is " ++ inSentence statement ++ ", and "
      [] -> ""
    inSentence Conclusion = "the conclusion"
    inSentence statement = statementName statement

-- | The whole sentence, as plain text.
sentence :: Description -> String
sentence description = placeName description ++ reason description

-- | Where a cell of line n sits, in the words 'describe' uses: "Line 1, premise 2, ∨".
cellName :: Int -> Cell -> String
cellName line cell = lineName line ++ ", " ++ statementName (cellStatement cell) ++ ", " ++ cellSymbol cell

-- | A place in the table. Lines count from 1.
data Location
  = InCell Int Cell
  | OnLine Int
  | -- | The verdict, or the table as a whole.
    OnVerdict
  deriving (Eq, Show)

-- | Where the problem belongs.
locate :: Problem -> Location
locate problem = case problem of
  NotForced line cell _ -> InCell line cell
  AgainstAssumption line cell _ -> InCell line cell
  CrossWithoutContradiction line cell -> InCell line cell
  CrossWithoutValue line cell -> InCell line cell
  UnmarkedContradiction line cell -> InCell line cell
  NotClosed line -> OnLine line
  MissingValue line _ -> OnLine line
  AssumptionFails line _ _ -> OnLine line
  MissingCase _ -> OnVerdict
  NoOpenLine -> OnVerdict
  NoLines -> OnVerdict

lineName :: Int -> String
lineName line = "Line " ++ show line

truth :: Bool -> String
truth True = "T"
truth False = "F"
