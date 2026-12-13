module Main (main) where

import Control.Monad (unless)
import qualified Data.List.NonEmpty as NonEmpty
import Reductio.Check
import Reductio.Feedback (describe, sentence)
import System.Exit (exitFailure)
import Cases
import Properties (properties)
import Test.QuickCheck (Args (..), Property, isSuccess, quickCheckWithResult, stdArgs)

main :: IO ()
main = do
  caseFailures <- mapM runCase cases
  let failed = length (filter not caseFailures)
  putStrLn (show (length cases - failed) ++ "/" ++ show (length cases) ++ " cases passed")
  results <- mapM runProperty properties
  unless (failed == 0 && and results) exitFailure

runProperty :: (String, Property) -> IO Bool
runProperty (name, prop) = do
  putStr (name ++ ": ")
  result <- quickCheckWithResult stdArgs {maxSuccess = 2000, maxDiscardRatio = 50} prop
  pure (isSuccess result)

runCase :: (String, Attempt, Expectation) -> IO Bool
runCase (name, attempt, expectation) = do
  let result = check attempt
      ok = case (expectation, result) of
        (Accept, Accepted) -> True
        (Reject, Rejected _) -> True
        (RejectWith wanted, Rejected found) -> all (`elem` NonEmpty.toList found) wanted
        (RejectExactly wanted, Rejected found) -> NonEmpty.toList found == wanted
        _ -> False
  unless ok $ do
    putStrLn ("FAIL: " ++ name)
    case result of
      Accepted -> putStrLn "  accepted"
      Rejected problems -> mapM_ (putStrLn . ("  " ++) . sentence . describe (attemptTask attempt)) (NonEmpty.toList problems)
  pure ok
