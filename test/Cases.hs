-- | Hand-written tables: textbook stories, arguments, and sets, and mistakes the
-- checker must catch.
module Cases (Expectation (..), cases) where

import qualified Data.Map.Strict as Map
import Reductio.Check
import Reductio.Formula
import Notation

-- | What checking a case must give. 'RejectWith' problems must all be reported.
-- 'RejectExactly' problems must be all that is reported, in order.
data Expectation = Accept | Reject | RejectWith [Problem] | RejectExactly [Problem]

story1, story2, story3, modusPonens, affirming, chain, biconditional, disjunction, nestedDisjunction, trials :: String
story1 = "A ⊃ (B ∨ C) / B ⊃ C // A ⊃ C"
story2 = "A ⊃ B / C ∨ A // B • C"
story3 = "A ⊃ B / B ⊃ C / A • ~C // D"
modusPonens = "A ⊃ B / A // B"
affirming = "A ⊃ B / B // A"
chain = "A ≡ B / B ≡ C // A ≡ C"
biconditional = "A ≡ B // (A ⊃ B) • (B ⊃ A)"
disjunction = "A ∨ B // A"
nestedDisjunction = "(A ∨ B) ∨ C"
trials = "A ∨ B / A ≡ B // B • A"

-- Sets of statements, tested for consistency.
consistent, inconsistent, inconsistentByCases, forcedSet, choiceSet, trialSet :: String
consistent = "A ∨ B / B ⊃ C / ~(A • C)"
inconsistent = "A ∨ B / B ⊃ (C ∨ A) / C ⊃ ~B / ~A"
inconsistentByCases = "A ≡ B / A ∨ B / ~A ∨ ~B"
forcedSet = "A ∨ B / ~A"
choiceSet = "A / ~B / (A • B) ∨ A"
trialSet = "A ∨ B / A ≡ B"

cases :: [(String, Attempt, Expectation)]
cases =
  [ ("story 1, the book's line", attempt story1 Closed ["T Tx F F F F T F T F F"], Accept)
  , ("story 1, modus ponens first, ✗ on C", attempt story1 Closed ["T T T T F T T Tx T F F"], Accept)
  , ("story 1, modus ponens first, ✗ on ⊃", attempt story1 Closed ["T T T T F T Tx T T F F"], Accept)
  , ("story 1, most cells blank", attempt story1 Closed [". Tx . . . F T . T F F"], Accept)
  , ("story 1, all T with a ✗", attempt story1 Closed ["T T T T T T T T T Tx T"], Reject)
  , ("story 1 called invalid", attempt story1 Open ["T Tx F F F F T F T F F"], RejectWith [NoOpenLine])
  , ( "story 1, contradiction left unmarked"
    , attempt story1 Closed ["T T T T F T T T T F F"]
    , RejectWith [UnmarkedContradiction 1 (cellNumber story1 8), NotClosed 1]
    )
  , ( "story 2, the book's three lines"
    , attempt story2 Open ["T T T F T T t F f", ". T . . T . f F t", ". T . . T . f F f"]
    , Accept
    )
  , ("story 2, one line, a trial value for A", attempt story2 Open ["T T T F T t T F F"], Accept)
  , ("story 2, one line, a trial value for the conclusion", attempt story2 Open ["T T T F T T t F f"], Accept)
  , ("story 2 called valid", attempt story2 Closed ["T T T F T t T F F"], RejectWith [NotClosed 1])
  , ( "story 2, guesses not marked as choices"
    , attempt story2 Open ["T T T F T T T F F"]
    , RejectWith [NotForced 1 (cellNumber story2 1) True]
    )
  , ( "story 2, the open line missing a letter"
    , attempt story2 Open ["T T . F T t . F F"]
    , RejectWith [MissingValue 1 'B']
    )
  , ("story 3, inconsistent premises", attempt story3 Closed ["T T T T Tx F T T T F F"], Accept)
  , ("modus ponens is valid", attempt modusPonens Closed ["T Tx F T F"], Accept)
  , ("affirming the consequent is invalid", attempt affirming Open ["F T T T F"], Accept)
  , ("affirming the consequent called valid", attempt affirming Closed ["F T T T F"], RejectWith [NotClosed 1])
  , ( "a ✗ on a blank cell"
    , attempt modusPonens Closed [". x . . ."]
    , RejectWith [CrossWithoutValue 1 (cellNumber modusPonens 2)]
    )
  , ( "story 1, a ✗ on a blank cell and nothing else"
    , attempt story1 Closed [". . . . x . . . . . ."]
    , RejectWith [CrossWithoutValue 1 (cellNumber story1 5)]
    )
  , ( "✗ where nothing conflicts"
    , attempt affirming Open ["F T T T Fx"]
    , RejectWith [CrossWithoutContradiction 1 (cellNumber affirming 5), NoOpenLine]
    )
  , ( "an unmarked trial value is blamed, not the ✗ that follows from it"
    , attempt trials Closed ["T T . t T T T Fx T", "F Tx F F T F F F F"]
    , RejectExactly [NotForced 2 (cellNumber trials n) False | n <- [1, 3, 4, 6, 7, 9]]
    )
  , ("chain, both cases", attempt chain Closed [chainTrue, chainFalse], Accept)
  , ("chain, lines in the other order", attempt chain Closed [chainFalse, chainTrue], Accept)
  , ( "chain, missing case"
    , attempt chain Closed [chainTrue]
    , RejectWith [MissingCase (Map.fromList [('A', False)])]
    )
  , ( "a missing case that a line half tries"
    , attempt nestedDisjunction Closed ["t T . T .", "f T t T ."]
    , RejectWith [MissingCase (Map.fromList [('A', False), ('B', False)])]
    )
  , ( "a missing case that a line half tries, lines in the other order"
    , attempt nestedDisjunction Closed ["f T t T .", "t T . T ."]
    , RejectWith [MissingCase (Map.fromList [('A', False), ('B', False)])]
    )
  , ( "a missing case whose values each have a line"
    , attempt nestedDisjunction Closed ["t T f T .", "t T t T .", "f T t T ."]
    , RejectWith [MissingCase (Map.fromList [('A', False), ('B', False)])]
    )
  , ( "a trial value for a compound"
    , attempt biconditional Closed ["F Tx T F t T F T F F", "T Tx F T f F F F T T"]
    , Accept
    )
  , ( "Hurley's three ways for a false conjunction"
    , attempt
        biconditional
        Closed
        ["F Tx T F t T F T f F", "T Tx F T f F F F t T", "T T F T f F F Tx f T"]
    , Accept
    )
  , ("a premise that is also the conclusion", attempt "P // P" Closed ["T Fx"], Accept)
  , ( "a premise that is also the conclusion, called invalid"
    , attempt "P // P" Open ["T ."]
    , RejectWith [AssumptionFails 1 Conclusion False]
    )
  , ("disjunction, correct", attempt disjunction Open ["F T T F"], Accept)
  , ( "disjunction, wrong letter"
    , attempt disjunction Open ["F T F F"]
    , RejectWith [NotForced 1 (cellNumber disjunction 3) False]
    )
  , ( "disjunction, against the assumption"
    , attempt disjunction Open ["F T T T"]
    , RejectWith [AgainstAssumption 1 (cellNumber disjunction 4) True]
    )
  , ("a blank conclusion is still assumed false", attempt "A ⊃ B / A // C" Open ["T T T T ."], Accept)
  , ( "a choice against the assumption"
    , attempt "A ∨ B" Open ["t f t"]
    , RejectWith [AgainstAssumption 1 (cellNumber "A ∨ B" 2) False]
    )
  , ( "a choice against the assumption, with ✗"
    , attempt modusPonens Closed [". fx . . .", "T Tx F T F"]
    , RejectWith [AgainstAssumption 1 (cellNumber modusPonens 2) False]
    )
  , ( "an open line with a choice its letters make false"
    , attempt choiceSet Open ["T T F T t F T T"]
    , RejectWith [UnmarkedContradiction 1 (cellNumber choiceSet 5)]
    )
  , ( "a line that clashes as written, beside an open line"
    , attempt trialSet Open ["T T T t T T", "F T F f T F"]
    , RejectExactly [UnmarkedContradiction 2 (cellNumber trialSet n) | n <- [1, 2, 3]]
    )
  , ( "a line that clashes as written, called inconsistent"
    , attempt trialSet Closed ["T T T t T T", "F T F f T F"]
    , RejectWith [UnmarkedContradiction 2 (cellNumber trialSet 2), NotClosed 1, NotClosed 2]
    )
  , ("a line that clashes as written, with ✗", attempt trialSet Open ["T T T t T T", "F T Fx f T F"], Accept)
  , ("a consistent set, a trial value for A", attempt consistent Open ["t T F F T F T T F F"], Accept)
  , ("a consistent set, a trial value for C", attempt consistent Open ["T T F F T f T T F F"], Accept)
  , ( "a consistent set, guess not marked as a choice"
    , attempt consistent Open ["T T F F T F T T F F"]
    , RejectWith [NotForced 1 (cellNumber consistent 1) True]
    )
  , ("a consistent set called inconsistent", attempt consistent Closed ["t T F F T F T T F F"], RejectWith [NotClosed 1])
  , ("an inconsistent set, ✗ on ~", attempt inconsistent Closed ["F T T T T T T F T T Tx T T F"], Accept)
  , ("an inconsistent set, ✗ on B", attempt inconsistent Closed ["F T T T T T T F T T T Fx T F"], Accept)
  , ( "an inconsistent set called consistent"
    , attempt inconsistent Open ["F T T T T T T F T T Tx T T F"]
    , RejectWith [NoOpenLine]
    )
  , ("an inconsistent set, both cases", attempt inconsistentByCases Closed [byCasesTrue, byCasesFalse], Accept)
  , ( "an inconsistent set, missing case"
    , attempt inconsistentByCases Closed [byCasesTrue]
    , RejectWith [MissingCase (Map.fromList [('A', False)])]
    )
  , ("a set with every value forced", attempt forcedSet Open ["F T T T F"], Accept)
  , ( "a set's open line missing a letter"
    , attempt forcedSet Open ["F T . T F"]
    , RejectWith [MissingValue 1 'B']
    )
  , ("a blank statement is still assumed true", attempt "~B / A" Open ["T F ."], Accept)
  ]
    ++ crossedWrongValues story2 "T T T F T t T F F"
    ++ crossedWrongValues affirming "F T T T F"
    ++ crossedWrongValues consistent "t T F F T F T T F F"
    ++ crossedWrongValues forcedSet "F T T T F"
  where
    chainTrue = "T T T T Tx F t F F"
    chainFalse = "F T F F Tx T f F T"
    byCasesTrue = "t T T T T T F T Tx F T"
    byCasesFalse = "f T F F Tx F . . . . ."

-- | Fake contradictions. Each takes a correct open line, writes one wrong value
-- with a ✗, and claims the closed-line verdict. All must be rejected.
crossedWrongValues :: String -> String -> [(String, Attempt, Expectation)]
crossedWrongValues text line =
  [ ( "wrong value with ✗ in cell " ++ show n ++ " of " ++ text
    , attempt text Closed [unwords (before ++ [wrong token ++ "x"] ++ after)]
    , Reject
    )
  | (n, (before, token : after)) <- zip [1 :: Int ..] [splitAt i tokens | i <- [0 .. length tokens - 1]]
  ]
  where
    tokens = words line
    wrong token = if token `elem` ["T", "t"] then "F" else "T"
