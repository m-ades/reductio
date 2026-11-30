-- | Forcing. Values belong to subformulas, not printed symbols, so Hurley's
-- copy rule is built in. A step forces a value on a formula or one of its
-- parts when every truth-table row that matches some of the others agrees.
module Reductio.Forcing
  ( Fact (..)
  , Givens (..)
  , Guards (..)
  , Run
  , follow
  , runValue
  , runContradiction
  , forces
  ) where

import Control.Monad (foldM)
import Data.List (nub, subsequences)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Reductio.Connective
import Reductio.Formula

-- | A formula's truth value.
data Fact = Fact Formula Bool
  deriving (Eq, Ord, Show)

-- | Values taken as true from the start.
newtype Givens = Givens [Fact]

-- | Values a run must not contradict but need not reach.
newtype Guards = Guards [Fact]

-- | One consistent way of following the steps from the givens.
data Run = Run
  { reached :: Map Formula Bool
  -- ^ Each formula's reached value. Missing means unreached, not false.
  , blocked :: Set Fact
  -- ^ Values a step gave from reached inputs, dropped because they contradict
  -- a protected value.
  }

-- | Every run from the givens. Steps against a given or an agreeing guard are
-- blocked. Where an unprotected formula would get both values, the runs split,
-- true first.
follow :: Givens -> Guards -> NonEmpty Run
follow (Givens givens) (Guards guards) = search (protections givens guards)
  where
    allSteps = stepsFrom givens [formula | Fact formula _ <- guards]
    search protection = case close allSteps protection of
      Settled run -> run :| []
      Clash formula ->
        search (Map.insert formula True protection) <> search (Map.insert formula False protection)

-- | The formula's reached value, if any.
runValue :: Formula -> Run -> Maybe Bool
runValue formula run = Map.lookup formula (reached run)

-- | The formula's second value if the run contradicts it: the run reached one
-- value, and a step from reached inputs gives the other.
runContradiction :: Formula -> Run -> Maybe Bool
runContradiction formula run = case runValue formula run of
  Just value | Fact formula (not value) `Set.member` blocked run -> Just (not value)
  _ -> Nothing

-- | Whether the givens force the fact. Givens that contradict themselves force
-- everything.
forces :: Givens -> Fact -> Bool
forces (Givens givens) (Fact formula value) =
  case close (stepsFrom givens [formula]) (protections givens []) of
    Clash _ -> True
    Settled run -> runValue formula run == Just value || any (contradicted run) (Set.toList (blocked run))
  where
    contradicted run (Fact f v) = runValue f run == Just (not v)

------------------------------------------------------------------------------
-- Steps

-- | If every input holds, so does the output.
data Step = Step [Fact] Fact
  deriving (Eq)

-- | Each given as a step with no inputs, then every step among all the
-- formulas and their subformulas.
stepsFrom :: [Fact] -> [Formula] -> [Step]
stepsFrom givens others = [Step [] fact | fact <- givens] ++ concatMap stepsAt universe
  where
    universe = nub (concatMap subformulas ([formula | Fact formula _ <- givens] ++ others))

-- | The steps the formula's main connective allows.
stepsAt :: Formula -> [Step]
stepsAt formula =
  nub
    [ Step inputs output
    | row <- truthTable formula
    , (target, output@(Fact outputFormula _)) <- zip [0 :: Int ..] row
    , knownPlaces <- subsequences [place | place <- [0 .. length row - 1], place /= target]
    , let inputs = [fact | (place, fact) <- zip [0 ..] row, place `elem` knownPlaces]
          matching = [other | other <- truthTable formula, all (`elem` other) inputs]
    , all (output `elem`) matching
    , outputFormula `notElem` [inputFormula | Fact inputFormula _ <- inputs] -- or a repeated part forces itself
    ]

-- | The truth-table rows: the formula's value, then each part's. A variable has
-- none. Rows that give a repeated part two values are dropped.
truthTable :: Formula -> [[Fact]]
truthTable (Variable _) = []
truthTable formula@(Unary c part) =
  [[Fact formula (applyUnary c x), Fact part x] | x <- [True, False]]
truthTable formula@(Binary c left right) =
  [ [Fact formula (applyBinary c x y), Fact left x, Fact right y]
  | x <- [True, False]
  , y <- [True, False]
  , left /= right || x == y
  ]

------------------------------------------------------------------------------
-- Closing a run

-- | The value each formula must keep: its one given value, or else its one
-- guarded value.
protections :: [Fact] -> [Fact] -> Map Formula Bool
protections givens guards = Map.union (single givens) (single guards)
  where
    single facts = Map.mapMaybe id (Map.fromListWith agree [(formula, Just value) | Fact formula value <- facts])
    agree a b = if a == b then a else Nothing

data Outcome
  = Settled Run
  | -- | An unprotected formula would get both values.
    Clash Formula

-- | Takes steps until nothing changes. A step against a protected value is
-- blocked. One against an unprotected value is a clash.
close :: [Step] -> Map Formula Bool -> Outcome
close allSteps protection = go (Run Map.empty Set.empty)
  where
    go run = case foldM takeStep (run, False) allSteps of
      Left formula -> Clash formula
      Right (run', changed) -> if changed then go run' else Settled run'
    takeStep (run, changed) (Step inputs (Fact formula value))
      | not (all (holds run) inputs) = Right (run, changed)
      | runValue formula run == Just value = Right (run, changed)
      | Map.lookup formula protection == Just (not value) =
          Right (run {blocked = Set.insert (Fact formula value) (blocked run)}, changed)
      | runValue formula run == Just (not value) = Left formula
      | otherwise = Right (run {reached = Map.insert formula value (reached run)}, True)
    holds run (Fact formula value) = runValue formula run == Just value
