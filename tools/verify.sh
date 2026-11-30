#!/usr/bin/env bash
# Compile every file and print the axioms of its main theorems.
# Usage: tools/verify.sh <directory containing a lake project with the pinned Mathlib>
set -u
ENV_DIR="$1"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/tools/verify.log"
: > "$OUT"
check() {
  local file="$1"; shift
  local tmp="$ROOT/tools/_check_$(basename "$file")"
  cp "$ROOT/UltrashortGoldbach/$file" "$tmp"
  for thm in "$@"; do printf '\n#print axioms %s\n' "$thm" >> "$tmp"; done
  echo "== $file" >> "$OUT"
  local start=$(date +%s)
  (cd "$ENV_DIR" && lake env lean "$tmp") >> "$OUT" 2>&1
  echo "exit=$? seconds=$(( $(date +%s) - start ))" >> "$OUT"
  rm -f "$tmp"
}
check OppermannAndR53.lean \
  UltrashortRestrictedHitResearch.oppermannesque_of_restricted_hit \
  UltrashortRestrictedHitResearch.ConditionalR.RestrictedHit53_of_H1_H2
check RHLogBand.lean UltrashortRestrictedHitRH.restrictedHitLogBand_of_vonKoch_Li
check DenseOppermannCut.lean UltrashortGoldbach.frozen_of_denseOppermann_li
echo done >> "$OUT"
