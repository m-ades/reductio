-- | Formulas and tasks: their types, parsing, and printing. Parsing and
-- printing share precedence, brackets, and separators, so they live together.
module Reductio.Formula
  ( Formula (..)
  , Argument (..)
  , Task (..)
  , Statement (..)
  , statements
  , statementName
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

import Data.Char (isAsciiUpper, isSpace, toUpper)
import Data.List (find, isPrefixOf, nub, sortOn)
import Data.Maybe (mapMaybe)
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

-- | The statement's name: "premise 2", "conclusion" or "statement 3".
statementName :: Statement -> String
statementName (Premise n) = "premise " ++ show n
statementName Conclusion = "conclusion"
statementName (Member n) = "statement " ++ show n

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
-- at any depth. An error names the statement and what's wrong with it.
parseTask :: String -> Either ParseError Task
parseTask text = case break isConclusionSeparator tokens of
  (before, Located offset _ : after) -> do
    premiseFormulas <-
      if null before then Right [] else sequence (zipWith parseStatement (map Premise [1 ..]) (pieces offset before))
    conclusionFormula <- parseStatement Conclusion (end, after)
    Right (Validity (Argument premiseFormulas conclusionFormula))
  (_, []) -> Consistency <$> sequence (zipWith parseStatement (map Member [1 ..]) (pieces end tokens))
  where
    tokens = tokenize text
    end = length text
    isConclusionSeparator (Located _ token) = token == ConclusionSeparatorToken

data Token
  = VariableToken Char
  | UnaryToken UnaryConnective
  | BinaryToken BinaryConnective
  | OpenToken Char
  | CloseToken Char
  | StatementSeparatorToken
  | ConclusionSeparatorToken
  | UnknownToken Char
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

tokenize :: String -> [Located]
tokenize = go 0
  where
    go _ [] = []
    go offset text@(c : rest)
      | isSpace c = go (offset + 1) rest
      | isAsciiUpper c = Located offset (VariableToken c) : go (offset + 1) rest
      | otherwise = case find (\(spelling, _) -> spelling `isPrefixOf` text) spellings of
          Just (spelling, token) -> Located offset token : go (offset + length spelling) (drop (length spelling) text)
          Nothing -> Located offset (UnknownToken c) : go (offset + 1) rest

-- | Splits at statement separators. Each piece carries the offset to blame if
-- it is empty: the separator after it.
pieces :: Int -> [Located] -> [(Int, [Located])]
pieces finalOffset tokens = case break isStatementSeparator tokens of
  (piece, Located offset _ : rest) -> (offset, piece) : pieces finalOffset rest
  (piece, []) -> [(finalOffset, piece)]
  where
    isStatementSeparator (Located _ token) = token == StatementSeparatorToken

-- | What's wrong in one statement, and the offset to select.
data Fault = Fault Int String

-- | One statement. It must use every token.
parseStatement :: Statement -> (Int, [Located]) -> Either ParseError Formula
parseStatement statement (blame, tokens) = case parsed of
  Left (Fault offset reason) -> Left (ParseError offset (subject ++ " is malformed: " ++ reason ++ "."))
  Right formula -> Right formula
  where
    subject = case statement of
      Conclusion -> "The conclusion"
      _ -> capitalized (statementName statement)
    capitalized (first : rest) = toUpper first : rest
    capitalized [] = []
    parsed = case mapMaybe outOfPlace tokens of
      fault : _ -> Left fault
      [] -> case tokens of
        [] -> Left (Fault blame "it's empty")
        Located start _ : _ -> do
          (formula, rest) <- expression (Fault start "a bracket is never opened") 0 tokens -- only a ')' can stop a statement from starting
          case rest of
            [] -> Right formula
            Located offset (CloseToken _) : _ -> Left (Fault offset "a bracket is never opened")
            Located offset _ : _ -> Left (Fault offset "a connective is missing")

-- | The fault in a token that can't be anywhere in a statement. A separator
-- gets into a statement only after the conclusion's @//@.
outOfPlace :: Located -> Maybe Fault
outOfPlace (Located offset token) = case token of
  UnknownToken c -> Just (Fault offset ("'" ++ [c] ++ "' isn't a capital letter, a connective or a bracket"))
  StatementSeparatorToken -> secondStatement
  ConclusionSeparatorToken -> secondStatement
  _ -> Nothing
  where
    secondStatement = Just (Fault offset ("only one statement can follow '" ++ conclusionSeparator ++ "'"))

-- | The longest leading formula whose top-level connectives have precedence
-- @loosest@ or more. Gives @missing@ if the tokens run out or start with ')'.
expression :: Fault -> Int -> [Located] -> Either Fault (Formula, [Located])
expression missing loosest tokens = do
  (first, rest) <- operand missing tokens
  extend first Nothing rest
  where
    extend left previous rest = case rest of
      Located offset (BinaryToken c) : afterConnective
        | binaryPrecedence c >= loosest ->
            if previous == Just (binaryPrecedence c)
              then Left (Fault offset "brackets must show which connective is the main one")
              else do
                (right, rest') <- expression (missingRightSide offset (binarySymbol c)) (binaryPrecedence c + 1) afterConnective
                extend (Binary c left right) (Just (binaryPrecedence c)) rest'
      _ -> Right (left, rest)

-- | A letter, a negated operand, or a bracketed formula. Gives @missing@ if
-- the tokens run out or start with ')'.
operand :: Fault -> [Located] -> Either Fault (Formula, [Located])
operand missing tokens = case tokens of
  Located offset (UnaryToken c) : rest -> do
    (part, rest') <- operand (missingRightSide offset (unarySymbol c)) rest
    Right (Unary c part, rest')
  Located _ (VariableToken v) : rest -> Right (Variable v, rest)
  Located offset (OpenToken open) : rest -> do
    (inside, rest') <- expression (Fault offset "a bracket is empty") 0 rest
    case rest' of
      Located _ (CloseToken close) : rest'' | (open, close) `elem` brackets -> Right (inside, rest'')
      Located other _ : _ -> Left (Fault other "a connective or a closing bracket is missing")
      [] -> Left (Fault offset "a bracket is never closed")
  Located offset (BinaryToken c) : _ -> Left (Fault offset (binarySymbol c ++ " is missing its left side"))
  _ -> Left missing

missingRightSide :: Int -> String -> Fault
missingRightSide offset symbol = Fault offset (symbol ++ " is missing its right side")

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
