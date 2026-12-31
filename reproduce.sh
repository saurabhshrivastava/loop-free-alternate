#!/bin/bash
# One command validates "A Slack Calculus for Loop-Free Alternates" and the Internet-Draft:
#
#   bash reproduce.sh all     runs every test and proof, runs every measurement again from nothing
#                             and compares every measured number printed in the paper with the result
#
# Shorter levels:
#   bash reproduce.sh         quick: 27 checks, 2 to 5 minutes (tests, proofs, model checking on small
#                             graphs, and the numbers of the paper against the shipped measurement files)
#   bash reproduce.sh full    adds model checking on 5-router graphs, mutants, 40 traces, the C port:
#                             about 30 minutes
#   bash reproduce.sh bench   the quick checks and the measurement part of `all`
#   bash reproduce.sh setup   creates .venv with the pinned Python packages (requirements.txt), fetches
#                             the TLA+ tools and says what else is missing; `all` and `bench` do this by
#                             themselves when a package is missing (NO_SETUP=1 prevents it)
# In a container, with nothing to install:  docker build -t lfa . && docker run --rm lfa all
#
# Every check prints one line:  PASS / FAIL / SKIP  <claim id>  <what was checked>.
# A check is SKIPped (never passed silently) when its tool is not installed.  Exit status is 0 only if
# no check FAILed.  Full output of every command goes to validation_log.txt next to this script.
# To run some checks only, give a regular expression of ids:   ONLY='C5|M3' bash reproduce.sh full
#
# Measurements (levels all and bench): written to reproduced/results, never to results/.  The run ends
# with N2 (the new files equal the shipped ones, wall-clock columns aside) and N3 (the numbers of the
# paper equal the new files).  NPROC=8 uses 8 cores (default 4); the numbers do not depend on it.
# An interrupted run continues where it stopped; delete reproduced/ to start from nothing.
#
# Tools (versions used by the authors):
#   python3 3.13 (standard library only for C1-C3, C5-C14, N1)   numpy, scipy for C4;  z3-solver for P1, P3;
#                            networkx, topohub for the measurements: all pinned in requirements.txt
#   Coq 8.18                 apt-get install coq   (any 8.16 - 8.20 should work)
#   Java 21 and tla2tools.jar v1.7.4 (TLC, the stable release of 8 August 2024):
#       https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar
#       sha256 936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
#       put it at fv/tla/tla2tools.jar or set TLA_JAR=/path/to/tla2tools.jar  (the file under the tag
#       v1.8.0 is rebuilt nightly, so it has no fixed checksum; the checks pass with its build of
#       31 December 2026 too)
#   a C compiler for X1 (full level)
#
# The scripts are run from a scratch directory, by absolute path, with `python3 -I` (isolated mode).

LEVEL=${1:-quick}
HERE=$(cd "$(dirname "$0")" && pwd)
LOG="$HERE/validation_log.txt"
JAR=${TLA_JAR:-$HERE/fv/tla/tla2tools.jar}
JAR_SHA=936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
case "$LEVEL" in quick|full|all|bench|setup) ;; *) echo "usage: $0 [setup|quick|full|all|bench]"; exit 2;; esac

setup() {
  python3 -m venv "$HERE/.venv" && "$HERE/.venv/bin/pip" install -q -r "$HERE/requirements.txt" \
    || { echo "could not create .venv or install requirements.txt"; return 1; }
  echo "Python packages installed in $HERE/.venv (used automatically by this script)."
  if [ ! -f "$JAR" ]; then
    if curl -fsSL -o "$JAR" https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar \
       && echo "$JAR_SHA  $JAR" | sha256sum -c - > /dev/null 2>&1; then echo "TLA+ tools fetched and verified."
    else rm -f "$JAR"; echo "TLA+ tools not fetched: download tla2tools.jar v1.7.4 by hand to $JAR"; fi
  fi
  for t in java coqc cc; do command -v $t > /dev/null 2>&1 || echo "not installed: $t (its checks will be SKIPped; see the header of this script)"; done
  return 0
}
if [ "$LEVEL" = setup ]; then setup; exit $?; fi
if [ "$LEVEL" = all ] || [ "$LEVEL" = bench ]; then
  if [ ! -x "$HERE/.venv/bin/python3" ] && [ -z "$NO_SETUP" ] \
     && ! python3 -I -c "import numpy, scipy, networkx, topohub, z3" > /dev/null 2>&1; then
    echo "A Python package of requirements.txt is missing: installing all of them into $HERE/.venv."
    setup || echo "Setup failed; the checks that need the packages will be SKIPped."
  fi
fi

if [ -x "$HERE/.venv/bin/python3" ]; then PYBIN="$HERE/.venv/bin/python3"; else PYBIN=python3; fi
PY="$PYBIN -I"
PAPER="$HERE/paper/lfa_slack_calculus.tex"; [ -f "$PAPER" ] || PAPER="$HERE/../lfa_slack_calculus.tex"
DEEP=0; MEAS=0
[ "$LEVEL" = full ] || [ "$LEVEL" = all ] && DEEP=1
[ "$LEVEL" = bench ] || [ "$LEVEL" = all ] && MEAS=1
WORK=$(mktemp -d); cd "$WORK" || exit 2
: > "$LOG"; fails=0; passes=0; skips=0

check() {   # id, description, regular expression the output must contain, command...
  local id=$1 what=$2 want=$3; shift 3
  if [ -n "$ONLY" ] && ! echo "$id" | grep -Eq "^($ONLY)"; then return; fi
  { echo; echo "=== $id  $what"; echo "\$ $*"; } >> "$LOG"
  local out; out=$("$@" 2>&1); local rc=$?
  echo "$out" >> "$LOG"
  if [ $rc -eq 0 ] && echo "$out" | grep -Eq "$want"; then
    echo "PASS  $id  $what"; passes=$((passes+1))
  else
    echo "FAIL  $id  $what   (exit $rc; expected /$want/; see validation_log.txt)"; fails=$((fails+1))
  fi
}
skip() { echo "SKIP  $1  $2   ($3)"; echo "=== $1 SKIPPED: $3" >> "$LOG"; skips=$((skips+1)); }
have() { command -v "$1" > /dev/null 2>&1; }
pyhas() { $PYBIN -I -c "import $1" > /dev/null 2>&1; }
tlc() {     # module, configuration: prints TLC's verdict
  local d; d=$(mktemp -d); cp "$HERE"/fv/tla/*.tla "$HERE/fv/tla/$2" "$d/"
  ( cd "$d" && java -cp "$JAR" tlc2.TLC -workers auto -metadir "$d/md" -config "$2" "$1.tla" 2>&1 ) \
    | grep -E "No error has been found|is violated|distinct states found|Error" ; rm -rf "$d"
}

echo "Level: $LEVEL.  Log: $LOG"

# ---------------------------------------------------------------- code against oracles
check C1 "reference code: RFC transcription and slack pipeline return identical output" \
  "n= 200 .*identical output" $PY "$HERE/code/lfa_reference.py"
check C2 "reference code against an independent Floyd-Warshall oracle (721 graphs, ECMP included)" \
  "both functions agree with the oracle  OK" $PY "$HERE/code/test_reference.py"
check C3 "calculus identities, all pipelines, hop-count passes, path-walk baseline, ECMP" \
  "equal-cost multipath +OK" $PY "$HERE/code/test_frr.py" 200
if pyhas numpy && pyhas scipy; then
  check C4a "coverage by matrix products; reductions from matrix product and Negative Triangle" \
    "closed-form distances of the matrix-product instance OK" $PY "$HERE/code/test_dense.py"
  check C4b "rank-2 tropical product, modular products, PQ counts" \
    "check_meanwidth +OK" $PY "$HERE/code/test_lfa.py" 200
else skip C4 "network-wide coverage kernels" "numpy / scipy not installed"; fi
check C5 "incremental maintenance: state after every event equals recomputation" \
  "incremental maintenance equals recomputation  OK" $PY "$HERE/code/incremental.py" 1500
check C6 "TI-LFA from slack rows equals the RFC 9855 definitions: links, nodes, local shared-risk groups (brute-force oracle)" \
  "TI-LFA from slack rows equals the RFC 9855 definitions  OK" $PY "$HERE/code/tilfa.py" 400
check C7 "lower-bound constructions (Orthogonal Vectors, Hitting Set) behave as claimed" \
  "hitting-set gadget OK" $PY "$HERE/code/lower_bound_gadget.py" 400
check C9 "single-failure tables: patched output and state equal recomputation for every failure" \
  "single-failure tables equal recomputation  OK" $PY "$HERE/code/whatif.py" 400
if [ -f "$HERE/ietf/draft-shrivastava-rtgwg-lfa-slack-computation-00.xml" ]; then
  check C10 "the code listing in the Internet-Draft is the tested code and reproduces its test vector" \
    "draft listing OK" $PY "$HERE/code/check_draft_listing.py"
else skip C10 "Internet-Draft listing" "ietf/ directory not present"; fi
check C11 "batches of changes: one update, per-event updates and guarded update equal recomputation" \
  "updates equal recomputation and the reference code  OK" $PY "$HERE/code/batch.py" 300
check C12 "TI-LFA labels (links, nodes, shared-risk groups) kept up to date equal recomputation; labels change only where the bound allows" \
  "averages below the bound  OK" $PY "$HERE/code/tilfa_inc.py" 300
check C13 "micro-loop-free segment lists: loop-free and on the new shortest path in every mixture of old and new tables" \
  "follow the new shortest path  OK" $PY "$HERE/code/uloop.py" 300
check C14 "the six compared methods of boxes B.14-B.19 (poison flags, IAC, label per first hop, fixed runs, TBFH, Suzuki) agree with the RFC code; planted errors rejected" \
  "planted errors rejected: 12 of 12" $PY "$HERE/code/baselines.py" 300
check C8 "reference code on EVERY connected graph in the small scope (85,898 graphs)" \
  "exhaustive small-scope check \(quick\) OK: 85898 graphs" $PY "$HERE/fv/exhaustive_small.py" quick

# ---------------------------------------------------------------- proofs
if pyhas z3; then
  check P1 "22 point-wise statements proved by Z3 for all sizes" \
    "22 of 22 statements proved" $PY "$HERE/fv/z3_theorems.py"
  check P3 "7 point-wise statements behind the micro-loop-free lists proved by Z3 for all sizes" \
    "7 of 7 statements proved" $PY "$HERE/fv/z3_clear_pairs.py"
else skip P1 "Z3 statements" "pip install z3-solver"; skip P3 "Z3 statements, micro-loops" "pip install z3-solver"; fi
if have coqc; then
  coqdir=$(mktemp -d); cp "$HERE"/fv/coq/*.v "$coqdir/"
  coq_all() { ( cd "$coqdir" && coqc -Q . LFA Search.v && coqc -Q . LFA LFA.v && coqc -Q . LFA Existence.v ); }
  coq_closed() { local n; n=$(coq_all 2>&1 | tee -a "$LOG" | grep -c "Closed under the global context")
                 echo "axiom-free theorems: $n"; [ "$n" -ge 6 ]; }
  check P2 "Coq: calculus, rows, union-of-balls search proved for networks of any size, no axioms" \
    "axiom-free theorems: [6-9]" coq_closed
  rm -rf "$coqdir"
else skip P2 "Coq proofs" "apt-get install coq"; fi

# ---------------------------------------------------------------- model checking
if have java && [ -f "$JAR" ]; then
  for m in UnionOfBalls GroupedSweep RankTwo HopMasks; do
    check "M1-$m" "TLC: $m correct on every graph of its smallest scope, every interleaving" \
      "No error has been found" tlc $m $m.cfg
  done
  for p in fails protects ties; do
    check "M2-$p" "TLC probe: the case '$p' is reachable in the model (the invariant must be violated)" \
      "is violated" tlc UnionOfBalls probe_$p.cfg
  done
  if [ $DEEP = 1 ]; then
    check M3 "TLC: 7 deliberately wrong variants of the models are all rejected" \
      "all mutants rejected" bash "$HERE/fv/tla/mutants.sh" "$JAR"
    check M4 "trace validation: 40 runs of the real Python search are behaviours of the TLA+ model" \
      "trace validation OK" $PY "$HERE/fv/trace_validation.py" "$JAR" 40
    check M5 "TLC: UnionOfBalls on all 5-router graphs, costs 1-2" "No error has been found" tlc UnionOfBalls UnionOfBalls_N5W2.cfg
    check M6 "TLC: GroupedSweep on all 5-router graphs, costs 1-2" "No error has been found" tlc GroupedSweep GroupedSweep_N5W2.cfg
    check M7 "TLC: HopMasks on all 6-router graphs" "No error has been found" tlc HopMasks HopMasks_N6.cfg
  else
    check M4 "trace validation: 8 runs of the real Python search are behaviours of the TLA+ model" \
      "trace validation OK" $PY "$HERE/fv/trace_validation.py" "$JAR" 8
  fi
else skip M "TLA+ model checking" "needs java and tla2tools.jar, see the header of this script"; fi

# ---------------------------------------------------------------- compiled port (full level)
if [ $DEEP = 1 ]; then
  if command -v cc >/dev/null 2>&1 || command -v gcc >/dev/null 2>&1; then
    check X1 "compiled C99 port (code/c/lfa_bench.c): same output, arc scans and searches as the Python code" \
      "C implementation equals the Python code" $PY "$HERE/code/bench_c.py" 250
  else skip X1 "compiled C99 port" "no C compiler (cc or gcc)"; fi
fi

# ---------------------------------------------------------------- numbers of the paper
if [ -f "$PAPER" ]; then
  check N1 "every measured number in the tables and text of the paper equals the shipped measurement files" \
    "numbers of the paper equal the measurement files" $PY "$HERE/code/paper_numbers.py" check "$HERE/results" "$PAPER"
else skip N1 "numbers of the paper" "paper source not found next to this script"; fi

# ---------------------------------------------------------------- measurements, run again from nothing
if [ $MEAS = 1 ]; then
  if pyhas networkx && pyhas topohub && pyhas numpy && pyhas scipy; then
    FRESH=${FRESH:-$HERE/reproduced}; NPROC=${NPROC:-4}
    mkdir -p "$FRESH/results"; rm -rf "$FRESH/code"; cp -r "$HERE/code" "$FRESH/code"
    R="$FRESH/results"; C="$FRESH/code"     # the programs write to ../results next to their own folder
    export LFA_BUDGET=${LFA_BUDGET:-1000000} OPENBLAS_NUM_THREADS=1
    echo "Measurements are written to $R (resumable; delete $FRESH to start from nothing)."
    check B1 "whole problem on 225 topologies, every router: RFC, cap-16, path walk, this paper (outputs asserted identical)" "topozoo" \
      bash -c "[ -s '$R/pipeline_real.done' ] || { $PY '$C/bench_pipeline.py' real > '$R/pipeline_real.csv' && date > '$R/pipeline_real.done'; }; tail -2 '$R/pipeline_real.csv'"
    check B2 "whole problem on graphs with 100 to 1138 routers" "backbone/americas,hop" \
      bash -c "[ -s '$R/pipeline_large.done' ] || { $PY '$C/bench_pipeline.py' large gabriel/100/0 gabriel/200/0 gabriel/300/0 gabriel/500/0 backbone/north_america_nosc backbone/europe_nosc backbone/europe backbone/americas > '$R/pipeline_large.csv' && date > '$R/pipeline_large.done'; }; tail -2 '$R/pipeline_large.csv'"
    check B3 "local LFAs on routers of high degree" "ba-5000" \
      bash -c "[ -s '$R/local_lfa.done' ] || { $PY '$C/bench_local.py' > '$R/local_lfa.csv' && date > '$R/local_lfa.done'; }; tail -2 '$R/local_lfa.csv'"
    check B4 "multi-core scheduling model" "backbone/americas-geo" \
      bash -c "[ -s '$R/parallel_model.done' ] || { $PY '$C/bench_parallel.py' > '$R/parallel_model.csv' && date > '$R/parallel_model.done'; }; tail -2 '$R/parallel_model.csv'"
    check B5 "network-wide coverage by matrix products (wall-clock only)" "hop-count node protection" \
      bash -c "[ -s '$R/dense_gemm.done' ] || { $PY '$C/bench_dense.py' > '$R/dense_gemm.csv' && date > '$R/dense_gemm.done'; }; tail -2 '$R/dense_gemm.csv'"
    check B6 "every compared method on 225 topologies, every router" "TI-LFA link protection by degree" \
      $PY "$C/baselines.py" bench $NPROC
    check B7 "TI-LFA on 225 topologies, every router" "link protection" \
      bash -c "$PY '$C/bench_tilfa.py' $NPROC > /dev/null && cat '$R/tilfa_summary.txt'"
    check B8 "TI-LFA for shared-risk groups (pairs of links) on 225 topologies" "repair paths" \
      $PY "$C/bench_tilfa.py" srlg $NPROC
    check B9 "incremental maintenance on 225 topologies" "link_down" \
      bash -c "$PY '$C/bench_incremental.py' $NPROC && cat '$R/incremental_summary.txt'"
    check B10 "single-failure tables on 225 topologies" "failures tabulated" $PY "$C/whatif.py" bench $NPROC
    check B11 "exact distance labels on 225 topologies (negative result)" "label size per router" \
      $PY "$C/labels_experiment.py"
    check B12 "batches of 1 to 32 changes on 225 topologies, mixed events and link events only" \
      "every final state checked against recomputation" \
      bash -c "$PY '$C/batch.py' bench $NPROC && $PY '$C/batch.py' bench $NPROC links"
    check B13 "TI-LFA labels under link failures and repairs on 225 topologies" "link down" \
      $PY "$C/tilfa_inc.py" bench $NPROC
    check B14 "micro-loop-free lists for link failures and repairs on 225 topologies" "link down" \
      $PY "$C/uloop.py" bench $NPROC
    check N2 "the measurement files produced by this run equal the shipped ones (wall-clock columns aside)" \
      "regenerated files equal the shipped ones" $PY "$HERE/code/paper_numbers.py" compare "$HERE/results" "$R"
    if [ -f "$PAPER" ]; then
      check N3 "every measured number in the paper equals what this run produced" \
        "numbers of the paper equal the measurement files" $PY "$HERE/code/paper_numbers.py" check "$R" "$PAPER"
    fi
  else skip B "measurements" "bash reproduce.sh setup, or: pip install -r requirements.txt"; fi
fi

rm -rf "$WORK"
echo "$passes passed, $fails failed, $skips skipped.  Details: $LOG"
[ $skips -gt 0 ] && echo "Skipped checks need a tool that is not installed: bash reproduce.sh setup lists what is missing."
[ $fails -eq 0 ]
