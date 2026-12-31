# Loop-free alternates by slack calculus

Reference code, formal proofs, measurements and the paper

**A Slack Calculus for Loop-Free Alternates: Exact Fast-Reroute Computation, Incremental Maintenance, TI-LFA
and Lower Bounds**, Saurabh Shrivastava, 31 December 2026:
[`paper/lfa_slack_calculus.pdf`](paper/lfa_slack_calculus.pdf), source next to it. An Internet-Draft
prepared from the paper is in `ietf/` (not yet submitted to the IETF).

One command runs every test and proof and reproduces every measured number of the paper. Anyone who uses
this work is asked to [cite it](#how-to-cite).

## Reproduce everything with one command

    bash reproduce.sh all

This runs every test and proof, runs every measurement again from nothing into `reproduced/results`, and
compares every measured number printed in the paper with what the run produced. It prints one line per
claim (PASS, FAIL or SKIP), ends with a count, and its exit status is 0 only if nothing failed. Time:
about an hour on 4 cores (some 30 minutes of tests, proofs and model checking and some 25 minutes of
measurements).

Nothing to install by hand, in a container (Ubuntu 24.04, Python 3.12, Coq 8.18, Java 21):

    docker build -t lfa . && docker run --rm lfa all

Shorter levels:

    bash reproduce.sh          # quick, 2 to 5 minutes: 27 checks (tests, Z3, Coq, TLA+ on 4-router graphs,
                               #   and the numbers of the paper against the shipped measurement files)
    bash reproduce.sh full     # about 30 minutes: adds 5-router model checking, mutants, 40 traces, the C port
    bash reproduce.sh bench    # the quick checks plus the measurement part of `all`
    bash reproduce.sh setup    # creates .venv with the pinned Python packages, fetches the TLA+ tools,
                               #   lists what else is missing (`all` and `bench` do this by themselves)
    ONLY='C5|M3' bash reproduce.sh full    # some checks only
    NPROC=8 bash reproduce.sh all          # more cores for the measurements (the numbers do not change)

What you need: Python 3.12 or newer. The reference code and 14 of the 27 quick checks (C1 to C3, C5 to
C14 and N1) use the standard library only. The other checks need the packages pinned in `requirements.txt`
(installed by the script into `.venv`), Coq, Java with the TLA+ tools, and a C compiler; a check whose tool
is missing is reported as SKIP, never as passed. Versions and download locations are in the header of `reproduce.sh`.

### How the numbers of the paper are checked

| Check | What it compares | Line that must appear |
|---|---|---|
| N1 (every level) | each measured number printed in the paper against the shipped files in `results/` | `all numbers of the paper equal the measurement files` |
| B1 to B14 (`all`, `bench`) | every measurement program, run from nothing, writes `reproduced/results` | one PASS line each |
| N2 (`all`, `bench`) | the files of that run against the shipped ones, wall-clock columns left out | `all regenerated files equal the shipped ones` |
| N3 (`all`, `bench`) | each measured number printed in the paper against the files of that run | `all numbers of the paper equal the measurement files` |

`code/paper_numbers.py` does N1 to N3. It recomputes every cell of the nine tables that hold measurements
(with their captions), the figures of the abstract and of the claims table, and the sentences on batches of
changes and on shared-risk groups: 625 numbers. A printed number must be a rounding of the measured one; a
figure introduced by "about" must be within 10 per cent. Wall-clock times (62 cells) are not compared, because they depend on
the machine. Other measured numbers in the running text are copied from the same files, which N2 covers.
Random seeds are fixed, so a rerun gives the same files on any machine.

### One dataset for all methods

Every measurement on real networks uses the same 225 topologies: those of SNDlib and the Internet Topology
Zoo, as packaged by `topohub`, that have 5 to 200 routers. One function loads them (`load()` in
`code/bench_pipeline.py`), with geographic costs and with hop counts.

| Measurement | Routers | Methods run on them |
|---|---|---|
| From scratch (B1, B6, B7): Tables 8, 6 and 19 of the paper | every router, 6,232 per cost model | RFC 5286/7490/8102, cap-16, path walk, poison flags, IAC, label per first hop, fixed runs, TBFH, Suzuki, TI-LFA by definition, this work |
| Shared-risk groups (B8) | every router with at least 2 links, 4,382 | TI-LFA by definition, this work |
| After a change (B9, B10, B12 to B14) | a fixed-seed sample of routers and events per topology | RFC recomputed, RFC with incremental SPF, this work recomputed, this work updated |
| Larger graphs (B2: 100 to 1,138 routers), high degree (B3: random graphs) | a fixed-seed sample of routers | RFC, cap-16, path walk, this work |

Inside each row all compared methods see the same routers and the same events, and outputs that must be
equal are asserted equal.

## How to cite

If you use the code, the proofs, the results or the paper, please cite the paper together with this
repository:

    @misc{shrivastava2026slack,
      author       = {Saurabh Shrivastava},
      title        = {A Slack Calculus for Loop-Free Alternates: Exact Fast-Reroute Computation,
                      Incremental Maintenance, {TI-LFA} and Lower Bounds},
      year         = {2026},
      howpublished = {\url{https://github.com/saurabhshrivastava/loop-free-alternate}},
      note         = {Paper, reference code, formal proofs and measurements}
    }

`CITATION.cff` holds the same entry, and GitHub shows it under "Cite this repository". An arXiv number
will be added when the paper is posted there; please keep the repository address in the citation.

## Licence

- Code, proofs, scripts and result files (everything outside `paper/` and `ietf/`): BSD 3-Clause, see
  [`LICENSE`](LICENSE).
- The paper (`paper/`): Creative Commons Attribution 4.0 International, see [`paper/LICENSE`](paper/LICENSE).
- The Internet-Draft (`ietf/`) has not been submitted; it carries the copyright notice that IETF documents
  carry.

Both licences require that the copyright notice or the attribution is kept. A citation is a request, not a
licence condition.

## What the paper contains

1. **Calculus.** With the router's own SPF distances as potential, every RFC 5286 / 7490 / 8102 condition
   is a ball-membership test in one reduced quasi-metric. Q-space, PQ-space and the node-protecting
   extended P-space are read off the neighbours' slack rows.
2. **Per-router algorithm.** One SPF, one grouped (bitmask) sweep, one truncated "union of balls" search
   per failure class. Same output as the RFC procedure, ECMP included.
3. **Incremental maintenance.** The state is a set of shortest-path labels with a per-vertex cap; one
   update routine (Ramalingam-Reps with a cap) maintains it. Cost table for every compared method.
   A batch of changes (links and routers added, removed, re-costed) is one call; the result equals a
   computation from scratch whatever the grouping or order. Updates pay off for small batches (2 events
   with geographic costs, 8 with hop counts); larger batches are cheaper to recompute.
4. **Single-failure tables.** A first run about 20 times longer tabulates every single link and router
   failure; a failure is then a patch of about 20 table entries (median 6), which is optimal.
5. **TI-LFA (RFC 9855)** repair lists from the same rows: post-convergence distances of all protected
   links in one SPF in total, P/Q tests by comparison, closed form for link protection. A shared-risk group
   of links at the router costs what one link costs (same search, same tests, same update; Proposition 24).
6. **Loop-free convergence.** After one link failure, repair or cost change, segment lists of at most two
   segments that avoid micro-loops in every mixture of old and new forwarding tables, read off the update
   at a cost proportional to the affected routers (Theorem 23). One link event, symmetric costs.
7. **Lower bounds.** Complete alternate sets need (km)^(1-o(1)) under SETH; existence of node-protecting
   LFAs needs k^(2-o(1)) under the Hitting Set conjecture (hub routers).
8. **Verification.** Coq (any network size), Z3, TLA+/TLC, trace validation, exhaustive small graphs.
9. The main text (Sections 1 to 11, 35 pages) is self-contained. Appendices: validation guide, pseudocode and cost of every method, the reference Python listing,
   network-wide coverage classification (matrix multiplication / APSP), tensor geometry, verification details,
   full proofs of the longer statements, details of checks and measurements, detailed prior work and limitations.

## Measured (arc scans in SPF units per router; outputs asserted identical)

| | RFC | this work |
|---|---|---|
| From scratch, 225 real topologies (geo costs) | 16.9 (cap-16: 10.7, loses coverage) | 3.5 |
| From scratch, graphs with 100-1138 routers | 75-507 | 3.6-6.2 |
| One link or router change, state kept incrementally | 2.1-4.1 (incremental SPF on every tree) | 1.0-1.6 |
| One failure with single-failure tables | | patch of 20 entries on average |
| Batch of 2 / 4 / 8 / 16 changes, better of update and recomputation | 6.0 / 10.3 / 18.2 / 26.2 | 2.6 / 3.6 / 4.1 / 4.1 |
| TI-LFA, per router | 49.3 SPF runs if evaluated as defined (a count) | 6.4 |
| TI-LFA, link protection only, all links of a router | Suzuki's method (our reconstruction): 3.3 | 2.5 without rows, 4.2 with rows |
| Local LFAs only (mean degree 2.67) | RFC 5286: 3.67; label per first hop: 2.67; IAC: 2.69 (reconstructions) | 2.67 |
| Micro-loop-free segment lists after one link failure / repair, beyond the tree update | not published; by the definition one SPF per affected destination (3.1 on average) | 0.24 / 0.27 |
| TI-LFA labels after one link failure / repair | no incremental method published; recomputing the labels alone: 2.7 / 2.9 | 1.4 / 0.9 (update of the labels) |

## Files

- `code/lfa_reference.py`: the listing printed in the paper: RFC transcription and slack pipeline.
- `code/frr.py`, `dense.py`, `lfa.py`: full prototype (baselines, rank-2 search, hop passes, coverage kernels).
- `code/incremental.py`: capped dynamic labels, our state and the stateful RFC baseline.
- `code/batch.py`: batches of changes (test against recomputation, measurement by batch size).
- `code/c/lfa_bench.c`, `code/bench_c.py`: C99 port of the RFC procedure, its cap-16 variant and the slack
  pipeline; the script checks that it returns the same output with the same number of arc scans as the
  Python code (check X1 of `bash reproduce.sh full`).
- `code/whatif.py`: single-failure tables. `code/labels_experiment.py`: exact distance labels (negative result).
- `code/tilfa.py`: TI-LFA from the rows (link, node and local shared-risk group), with a brute-force oracle;
  `rows=False` computes link protection from the SPF and the local searches alone.
- `code/baselines.py`: the six compared methods that the paper gives as pseudocode boxes B.14 to B.19 (Q-space
  with poison flags, IAC, Dijkstra with a label per first hop, fixed number of runs, TBFH, Suzuki's TI-LFA
  computation), implemented from our reading of their descriptions, checked against the RFC code, with 12
  planted errors; `bench` measures them on the 225 topologies (`results/baselines_summary.txt`).
- `code/tilfa_inc.py`: TI-LFA labels kept up to date by the update routine of `incremental.py` (one label per
  router and protection mode); test against recomputation, check of the cost bound link by link, measurement.
- `code/uloop.py`: micro-loop-free segment lists after one link event, from the tree and the rows; test against a
  simulation of every mixture of old and new forwarding tables, also with all routers applying the rule.
- `code/lower_bound_gadget.py`: the two reductions, checked against all-pairs distances.
- `code/paper_numbers.py`: recomputes every measured number printed in the paper from the files in `results/`
  and compares; also compares two result folders (checks N1 to N3).
- `reproduce.sh`, `Makefile`, `requirements.txt`, `Dockerfile`: the one command, thin wrappers, pinned packages, container.
- `code/test_*.py`, `code/bench_*.py`: tests and benchmarks; numbers in `results/`.
- `fv/z3_theorems.py`, `fv/z3_clear_pairs.py`, `fv/tla/`, `fv/coq/`, `fv/trace_validation.py`, `fv/exhaustive_small.py`: formal verification.
- `ietf/`: Internet-Draft (RFCXML v3 source, text and HTML renderings). Not submitted.
- `results/`: the measurement files behind the tables. The raw per-event files (38 MB) are not kept in the
  repository; `bash reproduce.sh bench` writes them again.
