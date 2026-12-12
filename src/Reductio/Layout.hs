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

-- | A printed symbol, its cell, and the separator printed before it.
data Column = Column
  { columnSeparator :: Maybe String
  , columnText :: String
  , columnCell :: Maybe Cell
  -- ^ Brackets have none.
  }
  deriving (Eq, Show)

-- | The task's symbols, in the order 'renderTask' prints them. Separators
-- aren't columns: each one belongs to the symbol after it.
columns :: Task -> [Column]
columns task = zipWith column [0 ..] (concatMap printed (statements task))
  where
    printed (statement, formula) =
      zip3 (repeat statement) (separatorBefore statement : repeat Nothing) (formulaSymbols formula)
    column position (statement, separator, symbol) =
      Column separator (symbolText symbol) (Cell position statement (symbolText symbol) <$> symbolFormula symbol)
