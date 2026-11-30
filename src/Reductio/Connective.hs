-- | The connectives: how each is written, how tightly it binds, and what it
-- computes. Add a connective here and nowhere else.
module Reductio.Connective
  ( UnaryConnective (..)
  , BinaryConnective (..)
  , unarySymbol
  , binarySymbol
  , unaryAlternatives
  , binaryAlternatives
  , binaryPrecedence
  , applyUnary
  , applyBinary
  ) where

-- | A connective on one formula.
data UnaryConnective = Not
  deriving (Eq, Ord, Show, Enum, Bounded)

-- | A connective on two formulas.
data BinaryConnective = And | Or | If | Iff
  deriving (Eq, Ord, Show, Enum, Bounded)

-- | The printed symbol.
unarySymbol :: UnaryConnective -> String
unarySymbol Not = "~"

-- | The printed symbol.
binarySymbol :: BinaryConnective -> String
binarySymbol And = "•"
binarySymbol Or = "∨"
binarySymbol If = "⊃"
binarySymbol Iff = "≡"

-- | Other spellings the parser accepts.
unaryAlternatives :: UnaryConnective -> [String]
unaryAlternatives Not = ["¬", "-"]

-- | Other spellings the parser accepts. Letters are upper case, so @v@ can
-- only mean or.
binaryAlternatives :: BinaryConnective -> [String]
binaryAlternatives And = ["·", "∙", ".", "&", "∧", "^", "/\\"]
binaryAlternatives Or = ["v", "|", "\\/"]
binaryAlternatives If = [">", "->", "→", "=>"]
binaryAlternatives Iff = ["<->", "↔", "<=>", "="]

-- | Higher binds tighter. A binary part of equal precedence needs brackets.
-- Hurley gives all binary connectives one precedence. Negation binds tightest.
binaryPrecedence :: BinaryConnective -> Int
binaryPrecedence _ = 1

-- | The truth function.
applyUnary :: UnaryConnective -> Bool -> Bool
applyUnary Not p = not p

-- | The truth function, left part first.
applyBinary :: BinaryConnective -> Bool -> Bool -> Bool
applyBinary And p q = p && q
applyBinary Or p q = p || q
applyBinary If p q = not p || q
applyBinary Iff p q = p == q
