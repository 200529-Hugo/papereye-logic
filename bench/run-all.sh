#!/bin/sh
# Regenerate the CSV data of docs/research/report.md.
# Usage: sh bench/run-all.sh   (from the repository root)
set -e
cabal build exe:papereye-logic >/dev/null
P=$(cabal list-bin papereye-logic)
OUT=docs/research/data
mkdir -p "$OUT"
DPLL=dpll-first,dpll-occurrences,dpll-moms,dpll-jw,dpll-moms-nopure
"$P" bench ratio --vars 16 --instances 50 --seed 2026 > "$OUT/ratio-n16.csv"
"$P" bench ratio --vars 50 --instances 50 --seed 2026 --solvers "$DPLL" > "$OUT/ratio-n50.csv"
"$P" bench scaling --max-vars 75 --instances 30 --seed 2026 --brute-max-vars 20 \
  --solvers "brute,$DPLL" > "$OUT/scaling.csv"
"$P" bench pigeonhole --max-holes 8 --repeats 3 --brute-max-vars 20 \
  --solvers "brute,$DPLL" > "$OUT/pigeonhole.csv"
"$P" bench cnf-size --max-pairs 12 > "$OUT/cnf-size.csv"
{
  echo "date: $(date -u +%Y-%m-%dT%H:%MZ)"
  echo "machine: $(uname -sm) $(sysctl -n machdep.cpu.brand_string 2>/dev/null || true)"
  echo "ghc: $(ghc --numeric-version)"
  echo "cabal: $(cabal --numeric-version)"
  echo "build: cabal default (library -O1, executable -O2)"
  echo "source: sha256 of src/ and app/ $(find src app -name '*.hs' | sort | xargs shasum -a 256 | shasum -a 256 | cut -d' ' -f1)"
  echo "commands: see bench/run-all.sh (sha256 $(shasum -a 256 bench/run-all.sh | cut -d' ' -f1))"
} > "$OUT/environment.txt"
