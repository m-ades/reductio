-- | Tables as text. A line has one token per cell, in printed order: @.@ blank,
-- @T@ or @F@ written, @t@ or @f@ chosen. A trailing @x@ adds a ✗, as in @Tx@.
module Notation
  ( attempt
  , taskOf
  , cellsOf
  , cellNumber
  , problemsOf
  ) where

import Data.List (isSuffixOf)
import Data.List.NonEmpty (toList)
import qualified Data.Map.Strict as Map
import Reductio.Check
import Reductio.Formula
import Reductio.Layout

-- | The attempt for a task's text, a verdict, and lines.
attempt :: String -> Verdict -> [String] -> Attempt
attempt text verdict rows = Attempt task verdict (map toLine rows)
  where
    task = taskOf text
    cells = cellsOf task
    toLine row
      | length tokens /= length cells =
          error ("expected " ++ show (length cells) ++ " entries, got " ++ show row)
      | otherwise = Line (Map.fromList [(cell, e) | (cell, Just e) <- zip cells (map entry tokens)])
      where
        tokens = words row

entry :: String -> Maybe Entry
entry token = case (mark base, crossed) of
  (Nothing, False) -> Nothing
  (value, _) -> Just (Entry value crossed)
  where
    crossed = "x" `isSuffixOf` token
    base = if crossed then take (length token - 1) token else token
    mark "" = Nothing
    mark "." = Nothing
    mark "T" = Just (Written True)
    mark "F" = Just (Written False)
    mark "t" = Just (Chosen True)
    mark "f" = Just (Chosen False)
    mark other = error ("unknown entry " ++ show other)

-- | The task a text parses to. Tests use only texts that parse.
taskOf :: String -> Task
taskOf text = either (error . show) id (parseTask text)

-- | The task's cells in printed order.
cellsOf :: Task -> [Cell]
cellsOf task = [cell | Column _ _ (Just cell) <- columns task]

-- | The nth cell of the task, counting from 1.
cellNumber :: String -> Int -> Cell
cellNumber text n = cellsOf (taskOf text) !! (n - 1)

-- | The result's problems. None if accepted.
problemsOf :: Result -> [Problem]
problemsOf Accepted = []
problemsOf (Rejected problems) = toList problems
