-- | A small, self-contained pseudo-random generator (SplitMix64, Steele,
-- Lea and Flood 2014) so that benchmark instances are reproducible from a
-- seed without external dependencies.
module Logic.Random
  ( Gen
  , mkGen
  , nextWord64
  , uniformR
  , bernoulli
  , sampleDistinct
  ) where

import Data.Bits (shiftR, xor)
import Data.Word (Word64)

data Gen = Gen !Word64 !Word64

goldenGamma :: Word64
goldenGamma = 0x9e3779b97f4a7c15

mkGen :: Word64 -> Gen
mkGen seed = Gen (mix64 seed) goldenGamma

mix64 :: Word64 -> Word64
mix64 z0 =
  let z1 = (z0 `xor` (z0 `shiftR` 33)) * 0xff51afd7ed558ccd
      z2 = (z1 `xor` (z1 `shiftR` 33)) * 0xc4ceb9fe1a85ec53
   in z2 `xor` (z2 `shiftR` 33)

nextWord64 :: Gen -> (Word64, Gen)
nextWord64 (Gen s g) = let s' = s + g in (mix64 s', Gen s' g)

-- | Uniform integer in [lo, hi] by rejection sampling (no modulo bias).
uniformR :: (Int, Int) -> Gen -> (Int, Gen)
uniformR (lo, hi) g0
  | hi < lo = uniformR (hi, lo) g0
  | otherwise = go g0
  where
    range = fromIntegral (hi - lo) + 1 :: Word64
    limit = maxBound - (maxBound `mod` range)
    go g =
      let (w, g') = nextWord64 g
       in if w >= limit then go g' else (lo + fromIntegral (w `mod` range), g')

bernoulli :: Gen -> (Bool, Gen)
bernoulli g = let (w, g') = nextWord64 g in (w `shiftR` 63 == 1, g')

-- | k distinct integers from [lo, hi] (k must not exceed the range size).
sampleDistinct :: Int -> (Int, Int) -> Gen -> ([Int], Gen)
sampleDistinct k range@(lo, hi)
  | k > hi - lo + 1 = error "sampleDistinct: more values requested than the range holds"
  | otherwise = go k []
  where
    go 0 acc g = (reverse acc, g)
    go i acc g =
      let (x, g') = uniformR range g
       in if x `elem` acc then go i acc g' else go (i - 1) (x : acc) g'
