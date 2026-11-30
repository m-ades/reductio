-- | The task as a row of printed symbols, and which take a value. Only this
-- module maps positions to subformulas. The checker sees only cells.
module Reductio.Layout
  ( Cell
  , cellStatement
  , cellSymbol
  , cellFormula
  , Column (..)
  , columns
  ) where

import Reductio.Formula

-- | A printed letter or connective that takes a value. Cells sort by position.
data Cell = Cell
  { cellPosition :: Int
  , cellStatement :: Statement
  -- ^ The statement it sits in.
  , cellSymbol :: String
  -- ^ The printed letter or connective.
  , cellFormula :: Formula
  -- ^ The subformula whose value it holds.
  }
  deriving (Eq, Ord, Show)

-- | A printed symbol and its cell. Brackets and separators have none.
data Column = Column
  { columnText :: String
  , columnCell :: Maybe Cell
  }
  deriving (Eq, Show)

-- | The task's symbols, in the order 'renderTask' prints them.
columns :: Task -> [Column]
columns task = zipWith column [0 ..] (concatMap printed (statements task))
  where
    printed (statement, formula) =
      separator statement ++ [(Just statement, symbol) | symbol <- formulaSymbols formula]
    separator statement = case separatorBefore statement of
      Just text -> [(Nothing, Symbol text Nothing)]
      Nothing -> []
    column position (statement, symbol) = Column (symbolText symbol) cell
      where
        cell = case (statement, symbolFormula symbol) of
          (Just s, Just formula) -> Just (Cell position s (symbolText symbol) formula)
          _ -> Nothing
