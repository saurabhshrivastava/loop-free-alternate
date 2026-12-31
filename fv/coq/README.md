# Machine-checked proofs (Coq 8.18)

    apt-get install coq          # Ubuntu / Debian; any Coq 8.16 - 8.20 should work
    cd fv/coq && coqc -Q . LFA Search.v && coqc -Q . LFA LFA.v && coqc -Q . LFA Existence.v

`coqc` must finish without error.  `LFA.v` then prints "Closed under the global context" six times:
the main theorems use no axioms.  `Existence.v` prints the two standard axioms it uses (classical
logic and a choice principle) to show that a distance function exists.

| File | What is proved, for networks of any size |
|---|---|
| Search.v | A queue-based label-setting search with truncation and lazy deletion settles, for every vertex, the minimum key over all seeded walks (`settled_optimal`, valid at every moment, so stopping early is safe) and misses no vertex that has a live key (`search_complete`). Keys are any totally ordered set; steps must be inflationary and monotone. |
| LFA.v, Part A | Distances are a quasi-metric; slack, reduced distance, equation (1), descent identity (Lemma 2), three balls (Proposition 1), ball theorem (Theorem 3) for an arbitrary list of protected routers, monotonicity, decomposition. |
| LFA.v, Part B | Undirected networks: primary next hops, Q-space, extended P-space, node-protecting extended P-space and the radius rho read from slack rows, i.e. each arithmetic line of `slack_pipeline` in code/lfa_reference.py. |
| LFA.v, Part C | The slack rows are exactly what one truncated search per neighbour settles (`rows_found`, `rows_none`). The grouped sweep is this search with equal labels handled together. |
| LFA.v, Part D | Union-of-balls search (Theorem 11): a settled destination carries a candidate that satisfies the RFC 8102 suffix condition for every primary next hop, with the largest margin and the smallest identifier on ties (`union_of_balls_found`); an unsettled destination has no valid candidate (`union_of_balls_none`). |
| Existence.v | Every strongly connected network with positive costs has a function d satisfying the two hypotheses of LFA.v. |

What is NOT proved here: the Python code itself (it is tied to these models by the TLA+ trace
validation and by exhaustive and random tests), the cost bounds, the rank-2 search, the hop-count
passes, the incremental update and the TI-LFA procedure (tests and, for the first two, TLA+ models).
The search model takes `d` (hence the SPF of S) as given.
