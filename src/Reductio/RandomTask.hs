-- | Random tasks of the size a textbook sets.
module Reductio.RandomTask (randomTask) where

import Control.Monad (replicateM)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import System.Random (StdGen)
import System.Random.Stateful (StatefulGen, runStateGen_, uniformEnumM, uniformM, uniformRM)
import Reductio.Check (Verdict (..), truthTableVerdict)
import Reductio.Connective (BinaryConnective (Iff))
import Reductio.Formula
import Reductio.Layout (columns)

{-|
  A random argument of two or three premises, or a set of three or four
  statements. Half are valid or inconsistent, half invalid or consistent. Its
  letters are two to four of A, B, C and D, named in the order they're first
  printed, and its table has 7 to 12 columns. An argument's premises can all
  be true. At most one statement lacks a binary connective, and no statement
  repeats. No part of a statement is always true, always false, or always the
  same as one of its own parts.
-}
randomTask :: StdGen -> Task
randomTask generator = runStateGen_ generator $ \g -> do
  isArgument <- uniformM g
  isClosed <- uniformM g
  let wanted = if isClosed then Closed else Open
      draw = do
        lastLetter <- uniformRM ('B', 'D') g
        candidate <- lettered <$> (if isArgument then randomArgument lastLetter g else randomSet lastLetter g)
        if wellMade candidate && truthTableVerdict candidate == wanted then pure candidate else draw
  draw

randomArgument :: StatefulGen g m => Char -> g -> m Task
randomArgument lastLetter g = do
  count <- uniformRM (2, 3) g
  Validity <$> (Argument <$> replicateM count (randomStatement lastLetter g) <*> randomStatement lastLetter g)

randomSet :: StatefulGen g m => Char -> g -> m Task
randomSet lastLetter g = do
  count <- uniformRM (3, 4) g
  Consistency <$> replicateM count (randomStatement lastLetter g)

-- | A formula of up to two binary connectives, over the letters from A to the last.
randomStatement :: StatefulGen g m => Char -> g -> m Formula
randomStatement lastLetter g = do
  size <- uniformRM (0, 2) g
  randomFormula lastLetter size g

-- | A formula with this many binary connectives. One part in five is negated, never twice over.
randomFormula :: StatefulGen g m => Char -> Int -> g -> m Formula
randomFormula lastLetter size g = do
  core <-
    if size <= 0
      then Variable <$> uniformRM ('A', lastLetter) g
      else do
        leftSize <- uniformRM (0, size - 1) g
        Binary <$> uniformEnumM g <*> randomFormula lastLetter leftSize g <*> randomFormula lastLetter (size - 1 - leftSize) g
  negated <- (== 1) <$> uniformRM (1, 5 :: Int) g
  if negated
    then do
      connective <- uniformEnumM g
      pure (Unary connective core)
    else pure core

-- | Fewer columns make a task too slight to practice on.
minColumns :: Int
minColumns = 7

-- | The widest table that fits a phone 320px wide.
maxColumns :: Int
maxColumns = 12

wellMade :: Task -> Bool
wellMade candidate =
  length (nub (concatMap variables formulas)) >= 2
    && nub formulas == formulas
    && length (filter isLiteral formulas) <= 1
    && not (any idle (concatMap subformulas formulas))
    && premisesCanHold
    && length (columns candidate) `elem` [minColumns .. maxColumns]
  where
    formulas = map snd (statements candidate)
    isLiteral formula = null [c | Binary c _ _ <- subformulas formula]
    premisesCanHold = case candidate of
      Validity argument -> truthTableVerdict (Consistency (premises argument)) == Open
      Consistency _ -> True

-- | Whether the formula is always true, always false, or always the same as one of its parts.
idle :: Formula -> Bool
idle formula = isJust (constantValue formula) || any (equivalent formula) (parts formula)
  where
    equivalent a b = constantValue (Binary Iff a b) == Just True

-- | The formula's value if every truth table row gives it the same one.
constantValue :: Formula -> Maybe Bool
constantValue formula = valueUnder (const Nothing) formula

-- | The task with its letters renamed A, B, C… in the order they're first printed.
lettered :: Task -> Task
lettered original = case original of
  Validity (Argument premiseFormulas conclusionFormula) -> Validity (Argument (map rename premiseFormulas) (rename conclusionFormula))
  Consistency members -> Consistency (map rename members)
  where
    firstPrinted = nub [letter | (_, formula) <- statements original, Symbol _ (Just (Variable letter)) <- formulaSymbols formula]
    newName = Map.fromList (zip firstPrinted ['A' ..])
    rename (Variable letter) = Variable (Map.findWithDefault letter letter newName)
    rename (Unary c part) = Unary c (rename part)
    rename (Binary c left right) = Binary c (rename left) (rename right)
