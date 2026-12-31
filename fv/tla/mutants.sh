#!/bin/bash
# Mutation check of the TLA+ models: each deliberately wrong variant must be REJECTED by TLC.
# Usage: fv/tla/mutants.sh /path/to/tla2tools.jar
JAR=${1:-tla2tools.jar}; HERE=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); cp "$HERE/LFADefs.tla" "$W/"; fail=0
mut(){ # name module old new N MaxW invariants
  sed "s|$3|$4|" "$HERE/$2.tla" > "$W/$2.tla"
  if cmp -s "$HERE/$2.tla" "$W/$2.tla"; then echo "MUTANT $1: pattern not found"; fail=1; return; fi
  printf 'CONSTANTS N = %s  MaxW = %s\nINIT Init\nNEXT Next\nINVARIANTS %s\nCHECK_DEADLOCK FALSE\n' "$5" "$6" "$7" > "$W/$2.cfg"
  r=$(cd "$W" && java -cp "$JAR" tlc2.TLC -workers 1 -metadir "$W/md_$1" -config $2.cfg $2.tla 2>&1 | grep -E "Invariant .* is violated|No error has been found" | head -1)
  case "$r" in *violated*) echo "MUTANT $1 rejected: $r";; *) echo "MUTANT $1 NOT rejected: $r"; fail=1;; esac
  rm -f "$W"/*TTrace*; }
mut union_max_to_min   UnionOfBalls 'Rho(Y)   == Rad(d, Y) - SetMax' 'Rho(Y)   == Rad(d, Y) - SetMin' 4 2 "LabelsExact Correct"
mut union_no_truncation UnionOfBalls 'lab + RedCost(wt, d, v, y) < K}' 'lab + RedCost(wt, d, v, y) <= K}' 4 2 "LabelsExact Correct"
mut union_plain_cost   UnionOfBalls '{<<lab + RedCost(wt, d, v, z), src, z>> :' '{<<lab + Cost(wt, v, z), src, z>> :' 4 2 "LabelsExact Correct"
mut sweep_radius       GroupedSweep 'Rad(d, i) > lab + RedCost' 'Rad(d, i) >= lab + RedCost' 4 2 "SlackExact NoRepeatedGroup GroupBound RowsCorrect"
mut sweep_tie_order    GroupedSweep 'a\[1\] = b\[1\] /\\ h(a\[2\]) < h(b\[2\])' 'a[1] = b[1] /\\ h(a[2]) > h(b[2])' 4 2 "SlackExact NoRepeatedGroup GroupBound RowsCorrect"
mut rank2_one_record   RankTwo 'Full(v) == Len(recs\[v\]) >= 2' 'Full(v) == Len(recs[v]) >= 1' 4 2 "AtMostTwoExpansions BestCorrect"
mut hop_no_level_edge  HopMasks 'M0(v) \\cup (UNION {M0(u) : u \\in Side(v)}) \\cup' 'M0(v) \\cup' 5 1 "PassesCorrect LevelCharacterisation"
rm -rf "$W"; [ $fail = 0 ] && echo "all mutants rejected" || { echo "MUTATION CHECK FAILED"; exit 1; }
