module Main (main) where

import qualified CLISpec
import qualified LexerParserSpec
import qualified NormalFormSpec
import qualified PredSpec
import qualified PropSpec
import qualified SATSpec
import qualified SimplifySpec
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess)

main :: IO ()
main = hspec . modifyMaxSuccess (const 300) $ do
  describe "Lexer and parsers" LexerParserSpec.spec
  describe "Propositional semantics" PropSpec.spec
  describe "Simplification" SimplifySpec.spec
  describe "Normal forms" NormalFormSpec.spec
  describe "SAT solving" SATSpec.spec
  describe "Predicate logic" PredSpec.spec
  describe "Command-line interface" CLISpec.spec
