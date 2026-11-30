-- | Problems in words and places. The words name the line, statement, and
-- symbol, as in "line 1, premise 2, ∨: F isn't forced by anything".
module Reductio.Feedback
  ( describe
  , Location (..)
  , locate
  ) where

import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import Reductio.Check
import Reductio.Formula
import Reductio.Layout

-- | One sentence: where the problem is and what's wrong.
describe :: Problem -> String
describe problem = case problem of
  NotForced line cell value -> at line cell ++ truth value ++ " isn't forced by anything"
  AgainstAssumption line cell value -> at line cell ++ "the line assumes " ++ truth (not value) ++ " here"
  CrossWithoutContradiction line cell -> at line cell ++ "✗ marked but these values agree"
  CrossWithoutValue line cell -> at line cell ++ "✗ marked on a blank cell, so write a value here"
  UnmarkedContradiction line cell -> at line cell ++ "the line contradicts itself here, so mark it with ✗"
  NotClosed line -> "line " ++ show line ++ " has no ✗, so it doesn't end in a contradiction"
  MissingCase missing
    | Map.null missing -> "no line covers any case"
    | otherwise -> "no line covers the case " ++ intercalate ", " [[letter] ++ " = " ++ truth value | (letter, value) <- Map.toList missing]
  MissingValue line letter -> "line " ++ show line ++ ": " ++ [letter] ++ " has no value"
  AssumptionFails line statement value ->
    "line " ++ show line ++ ", " ++ statementName statement ++ ": the letter values don't make it " ++ truth value
  NoOpenLine -> "every line has a ✗, but this verdict needs a line without one"
  NoLines -> "the table has no lines yet"
  where
    at line cell = "line " ++ show line ++ ", " ++ statementName (cellStatement cell) ++ ", " ++ cellSymbol cell ++ ": "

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

statementName :: Statement -> String
statementName (Premise n) = "premise " ++ show n
statementName Conclusion = "conclusion"
statementName (Member n) = "statement " ++ show n

truth :: Bool -> String
truth True = "T"
truth False = "F"
