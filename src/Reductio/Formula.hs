-- | Formulas and tasks: their types, parsing, and printing. Parsing and
-- printing share precedence, brackets, and separators, so they live together.
module Reductio.Formula
  ( Formula (..)
  , Argument (..)
  , Task (..)
  , Statement (..)
  , statements
  , ParseError (..)
  , parseTask
  , Symbol (..)
  , formulaSymbols
  , separatorBefore
  , statementSeparator
  , conclusionSeparator
  , renderFormula
  , renderTask
  , variables
  , parts
  , subformulas
  , evaluate
  , valueUnder
  ) where

import Data.Char (isAsciiUpper, isSpace)
import Data.List (find, isPrefixOf, nub, sortOn)
import qualified Data.Set as Set
import Reductio.Connective

-- | A formula. Variables are the letters A to Z.
data Formula
  = Variable Char
  | Unary UnaryConnective Formula
  | Binary BinaryConnective Formula Formula
  deriving (Eq, Ord, Show)

-- | Premises, possibly none, and a conclusion.
data Argument = Argument
  { premises :: [Formula]
  , conclusion :: Formula
  }
  deriving (Eq, Show)

-- | An argument to test for validity, or a set of statements to test for
-- consistency.
data Task
  = Validity Argument
  | Consistency [Formula]
  deriving (Eq, Show)

-- | A statement's place in its task. Premises and members count from 1.
data Statement = Premise Int | Conclusion | Member Int
  deriving (Eq, Ord, Show)

-- | Each statement and its formula, in printed order.
statements :: Task -> [(Statement, Formula)]
statements (Validity argument) =
  [(Premise n, premise) | (n, premise) <- zip [1 ..] (premises argument)]
    ++ [(Conclusion, conclusion argument)]
statements (Consistency members) = [(Member n, member) | (n, member) <- zip [1 ..] members]

-- | Why the text isn't a task, and the offset where it fails.
data ParseError = ParseError
  { errorOffset :: Int
  , errorMessage :: String
  }
  deriving (Eq, Show)

-- | What prints before the statement: @∴@ before the conclusion, @,@ before
-- any other but the first.
separatorBefore :: Statement -> Maybe String
separatorBefore (Premise 1) = Nothing
separatorBefore (Member 1) = Nothing
separatorBefore Conclusion = Just conclusionSeparator
separatorBefore _ = Just statementSeparator

statementSeparator :: String
statementSeparator = ","

conclusionSeparator :: String
conclusionSeparator = "∴"

statementSeparatorAlternatives :: [String]
statementSeparatorAlternatives = ["/"]

conclusionSeparatorAlternatives :: [String]
conclusionSeparatorAlternatives = ["//", "⊢"]

-- | The brackets at a depth, counted from the inside: (), then [], then {}.
bracketPair :: Int -> (Char, Char)
bracketPair depth = case depth `mod` 3 of
  0 -> ('(', ')')
  1 -> ('[', ']')
  _ -> ('{', '}')

brackets :: [(Char, Char)]
brackets = map bracketPair [0, 1, 2]

------------------------------------------------------------------------------
-- Parsing

-- | Parses a task. @A ∨ B, ¬A@ is a set. @A → B, A ∴ B@ is an
-- argument. Any spelling from "Reductio.Connective" works, and any brackets
-- at any depth.
parseTask :: String -> Either ParseError Task
parseTask text = do
  tokens <- tokenize text
  let end = length text
  case break isConclusionSeparator tokens of
    (before, Located offset _ : after) -> do
      premiseFormulas <-
        if null before then Right [] else traverse parseStatement (pieces offset before)
      conclusionFormula <- parseStatement (end, after)
      Right (Validity (Argument premiseFormulas conclusionFormula))
    (_, []) -> Consistency <$> traverse parseStatement (pieces end tokens)
  where
    isConclusionSeparator (Located _ token) = token == ConclusionSeparatorToken

data Token
  = VariableToken Char
  | UnaryToken UnaryConnective
  | BinaryToken BinaryConnective
  | OpenToken Char
  | CloseToken Char
  | StatementSeparatorToken
  | ConclusionSeparatorToken
  deriving (Eq, Show)

-- | A token and its starting offset.
data Located = Located Int Token

-- | Every spelling, longest first, so @->@ beats @-@ and @//@ beats @/@.
spellings :: [(String, Token)]
spellings = sortOn (\(spelling, _) -> negate (length spelling)) (connectives ++ separators ++ bracketTokens)
  where
    connectives =
      [(s, UnaryToken c) | c <- [minBound .. maxBound], s <- unarySymbol c : unaryAlternatives c]
        ++ [(s, BinaryToken c) | c <- [minBound .. maxBound], s <- binarySymbol c : binaryAlternatives c]
    separators =
      [(s, StatementSeparatorToken) | s <- statementSeparator : statementSeparatorAlternatives]
        ++ [(s, ConclusionSeparatorToken) | s <- conclusionSeparator : conclusionSeparatorAlternatives]
    bracketTokens = concat [[([open], OpenToken open), ([close], CloseToken close)] | (open, close) <- brackets]

tokenize :: String -> Either ParseError [Located]
tokenize = go 0
  where
    go _ [] = Right []
    go offset text@(c : rest)
      | isSpace c = go (offset + 1) rest
      | isAsciiUpper c = (Located offset (VariableToken c) :) <$> go (offset + 1) rest
      | otherwise = case find (\(spelling, _) -> spelling `isPrefixOf` text) spellings of
          Just (spelling, token) ->
            (Located offset token :) <$> go (offset + length spelling) (drop (length spelling) text)
          Nothing -> Left (ParseError offset ("Use a capital letter, a connective or a bracket here, not " ++ [c] ++ "."))

-- | Splits at statement separators. Each piece carries the offset to blame if
-- it is empty: the separator after it.
pieces :: Int -> [Located] -> [(Int, [Located])]
pieces finalOffset tokens = case break isStatementSeparator tokens of
  (piece, Located offset _ : rest) -> (offset, piece) : pieces finalOffset rest
  (piece, []) -> [(finalOffset, piece)]
  where
    isStatementSeparator (Located _ token) = token == StatementSeparatorToken

-- | One statement. It must use every token.
parseStatement :: (Int, [Located]) -> Either ParseError Formula
parseStatement (blame, tokens) = do
  (formula, rest) <- expression blame 0 tokens
  case rest of
    [] -> Right formula
    Located offset (CloseToken _) : _ -> Left (ParseError offset "Remove this bracket or open it earlier.")
    Located offset _ : _ -> Left (ParseError offset "Add a connective here.")

-- | The longest leading formula whose top-level connectives have precedence
-- @loosest@ or more. Blames @blame@ if the tokens run out.
expression :: Int -> Int -> [Located] -> Either ParseError (Formula, [Located])
expression blame loosest tokens = do
  (first, rest) <- operand blame tokens
  extend first Nothing rest
  where
    extend left previous rest = case rest of
      Located offset (BinaryToken c) : afterConnective
        | binaryPrecedence c >= loosest ->
            if previous == Just (binaryPrecedence c)
              then Left (ParseError offset "Add brackets to show which connective is the main one.")
              else do
                (right, rest') <- expression blame (binaryPrecedence c + 1) afterConnective
                extend (Binary c left right) (Just (binaryPrecedence c)) rest'
      _ -> Right (left, rest)

-- | A letter, a negated operand, or a bracketed formula.
operand :: Int -> [Located] -> Either ParseError (Formula, [Located])
operand blame tokens = case tokens of
  Located _ (UnaryToken c) : rest -> do
    (part, rest') <- operand blame rest
    Right (Unary c part, rest')
  Located _ (VariableToken v) : rest -> Right (Variable v, rest)
  Located offset (OpenToken open) : rest -> do
    (inside, rest') <- expression blame 0 rest
    case rest' of
      Located _ (CloseToken close) : rest'' | (open, close) `elem` brackets -> Right (inside, rest'')
      Located other _ : _ -> Left (ParseError other "Add a connective or a closing bracket here.")
      [] -> Left (ParseError offset "Close this bracket.")
  Located offset _ : _ -> Left (ParseError offset "Add a capital letter, ¬ or a bracket here.")
  [] -> Left (ParseError blame "Add a formula here.")

------------------------------------------------------------------------------
-- Printing

-- | A printed symbol and the subformula it stands for. A letter stands for
-- itself, a connective for the formula it heads, a bracket for nothing.
data Symbol = Symbol
  { symbolText :: String
  , symbolFormula :: Maybe Formula
  }
  deriving (Eq, Show)

-- | The formula as printed, symbol by symbol, without outer brackets.
-- Parsing the text gives the formula back.
formulaSymbols :: Formula -> [Symbol]
formulaSymbols formula@(Variable v) = [Symbol [v] (Just formula)]
formulaSymbols formula@(Unary c part) =
  Symbol (unarySymbol c) (Just formula) : partSymbols formula part
formulaSymbols formula@(Binary c left right) =
  partSymbols formula left ++ [Symbol (binarySymbol c) (Just formula)] ++ partSymbols formula right

-- | A part's symbols, bracketed if its parent requires it.
partSymbols :: Formula -> Formula -> [Symbol]
partSymbols parent part
  | needsBrackets parent part = Symbol [open] Nothing : formulaSymbols part ++ [Symbol [close] Nothing]
  | otherwise = formulaSymbols part
  where
    (open, close) = bracketPair (bracketDepth part)

-- | Whether the part needs brackets: a binary part does under a negation, and
-- under a binary parent unless it binds tighter.
needsBrackets :: Formula -> Formula -> Bool
needsBrackets (Unary _ _) (Binary _ _ _) = True
needsBrackets (Binary c _ _) (Binary inner _ _) = binaryPrecedence inner <= binaryPrecedence c
needsBrackets _ _ = False

-- | How deep the printed brackets nest.
bracketDepth :: Formula -> Int
bracketDepth (Variable _) = 0
bracketDepth formula@(Unary _ part) = depthAsPart formula part
bracketDepth formula@(Binary _ left right) = max (depthAsPart formula left) (depthAsPart formula right)

depthAsPart :: Formula -> Formula -> Int
depthAsPart parent part
  | needsBrackets parent part = bracketDepth part + 1
  | otherwise = bracketDepth part

-- | The formula on one line, such as @¬(A ∧ B) → C@.
renderFormula :: Formula -> String
renderFormula formula = concatMap spaced (formulaSymbols formula)
  where
    spaced (Symbol text (Just (Binary _ _ _))) = " " ++ text ++ " "
    spaced (Symbol text _) = text

-- | The task on one line, such as @A → B, A ∴ B@. 'parseTask' reads it back.
renderTask :: Task -> String
renderTask task = concatMap printed (statements task)
  where
    printed (statement, formula) = case separatorBefore statement of
      Just separator | separator == statementSeparator -> separator ++ " " ++ renderFormula formula
      Just separator -> " " ++ separator ++ " " ++ renderFormula formula
      Nothing -> renderFormula formula

------------------------------------------------------------------------------
-- Structure and truth

-- | The variables, once each, in alphabetical order.
variables :: Formula -> [Char]
variables formula = Set.toAscList (Set.fromList [v | Variable v <- subformulas formula])

-- | The formula's immediate parts.
parts :: Formula -> [Formula]
parts (Variable _) = []
parts (Unary _ part) = [part]
parts (Binary _ left right) = [left, right]

-- | The formula and every formula inside it, each once.
subformulas :: Formula -> [Formula]
subformulas formula = nub (go formula)
  where
    go f = f : concatMap go (parts f)

-- | The formula's value under the given variable values.
evaluate :: (Char -> Bool) -> Formula -> Bool
evaluate value (Variable v) = value v
evaluate value (Unary c part) = applyUnary c (evaluate value part)
evaluate value (Binary c left right) = applyBinary c (evaluate value left) (evaluate value right)

-- | The formula's value when some variables have none. Nothing means their
-- values could still change it.
valueUnder :: (Char -> Maybe Bool) -> Formula -> Maybe Bool
valueUnder value formula = case nub [evaluate (completedBy choice) formula | choice <- completions] of
  [result] -> Just result
  _ -> Nothing
  where
    missing = [v | v <- variables formula, value v == Nothing]
    completions = sequence [[(v, True), (v, False)] | v <- missing]
    completedBy choice v = case value v of
      Just known -> known
      Nothing -> (v, True) `elem` choice
