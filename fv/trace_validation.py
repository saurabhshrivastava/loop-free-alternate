"""Trace validation: the settle events of the real Python search (code/lfa_reference.py,
union_of_balls) must be a behaviour of the TLA+ model fv/tla/UnionOfBalls.tla.

For each instance we run the real code, record the order in which it settles vertices (the insertion
order of the dictionary it returns) with labels and seeds, and ask TLC whether the model can produce
exactly this sequence from the same graph and failure class and then terminate.  The model computes
its own seeds from the RFC definitions, so a wrong seed, label, order or stopping point in the code
makes the trace unacceptable.  Acceptance shows up as TLC violating the invariant `NotAccepted`.
As a control, each batch also submits corrupted logs, which TLC must refuse.

Usage: python3 -I fv/trace_validation.py /path/to/tla2tools.jar [number of traces, default 40]
"""
import os, random, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "code"))
import lfa_reference as L

TRACE_MODULE = r"""---------------------------- MODULE TraceCheck ----------------------------
EXTENDS UnionOfBalls, Sequences
VARIABLE i
TraceWt == [p \in Pairs |-> %(wt)s]
Log == %(log)s
TraceInit ==
  /\ i = 0 /\ wt = TraceWt /\ d = Dist(wt) /\ E = %(E)d /\ H = %(H)s /\ tg = %(tg)s
  /\ queue = Seeds /\ settled = [v \in {} |-> <<0, 0>>] /\ pc = "run"
New == DOMAIN settled' \ DOMAIN settled
TraceNext ==
  \/ /\ Step
     /\ IF New = {} THEN i' = i
        ELSE /\ i < Len(Log)
             /\ LET v == CHOOSE x \in New : TRUE IN <<settled'[v][1], settled'[v][2], v>> = Log[i + 1]
             /\ i' = i + 1
  \/ (Finish \/ EarlyStop) /\ i' = i
  \/ Done /\ i' = i
NotAccepted == ~(pc = "done" /\ i = Len(Log))
=============================================================================
"""


def instance(rng):
    n = rng.randint(5, 7)
    adj = L.random_graph(n, rng.randint(1, n), rng.choice([1, 2, 3]), rng)
    S = rng.randrange(n)
    stats = {"spf": 0, "scans": 0, "searches": 0}
    out, _ = L.slack_pipeline(adj, S)
    h = L.spf(adj, S, stats)
    slack = L.grouped_sweep(adj, h, sorted(adj[S]), stats)            # the real rows
    sig = lambda N, v: slack[v].get(N, 0)
    nh = [[E for E in sorted(adj[S]) if adj[S][E] == h[E] and sig(E, D) == 2 * h[E]] for D in range(n)]
    classes = {}
    for D in range(n):
        for E in (nh[D] if D != S else []):
            if D != E:
                classes.setdefault((E, tuple(nh[D])), []).append(D)
    if not classes:
        return None
    (E, H), dests = rng.choice(sorted(classes.items()))
    targets = rng.sample(dests, rng.randint(1, len(dests)))
    rho = {Y: 2 * h[Y] - max(sig(X, Y) for X in H) for Y in out["pq_node"][E]}    # as in slack_pipeline
    K = max(rho.values(), default=0)
    found = L.union_of_balls(adj, h, {Y: K - r for Y, r in rho.items()}, K, targets, stats)   # the real search
    ren = {S: 1}
    for v in range(n):
        if v != S:
            ren[v] = len(ren) + 1
    log = [(lab, ren[Y], ren[v]) for v, (lab, Y) in found.items()]                 # settle order
    wt = {(min(ren[u], ren[v]), max(ren[u], ren[v])): c for u in range(n) for v, c in adj[u].items()}
    return dict(n=n, maxw=max(wt.values()), wt=wt, E=ren[E], H=sorted(ren[x] for x in H),
                tg=sorted(ren[x] for x in targets), log=log)


def tla_set(xs):
    return "{" + ", ".join(map(str, xs)) + "}"


def accepted(inst, jar, log=None):
    log = inst["log"] if log is None else log
    wt = "CASE " + " [] ".join(f"p = <<{a}, {b}>> -> {c}" for (a, b), c in sorted(inst["wt"].items())) + " [] OTHER -> 0"
    logs = "<<" + ", ".join(f"<<{a}, {b}, {c}>>" for a, b, c in log) + ">>"
    work = tempfile.mkdtemp()
    try:
        for f in ("LFADefs.tla", "UnionOfBalls.tla"):
            shutil.copy(os.path.join(HERE, "tla", f), work)
        open(os.path.join(work, "TraceCheck.tla"), "w").write(TRACE_MODULE % dict(
            wt=wt, log=logs, E=inst["E"], H=tla_set(inst["H"]), tg=tla_set(inst["tg"])))
        open(os.path.join(work, "TraceCheck.cfg"), "w").write(
            f"CONSTANTS N = {inst['n']}  MaxW = {inst['maxw']}\nINIT TraceInit\nNEXT TraceNext\n"
            "INVARIANTS NotAccepted\nCHECK_DEADLOCK FALSE\n")
        r = subprocess.run(["java", "-cp", jar, "tlc2.TLC", "-workers", "1", "-metadir", os.path.join(work, "md"),
                            "-config", "TraceCheck.cfg", "TraceCheck.tla"], cwd=work, capture_output=True, text=True)
        txt = r.stdout + r.stderr
        if "Invariant NotAccepted is violated" in txt:
            return True
        if "No error has been found" in txt:
            return False
        raise RuntimeError(txt[-1500:])
    finally:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    jar = os.path.abspath(sys.argv[1])
    want = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    rng = random.Random(4)
    ok = events = controls = refused = 0
    while ok < want:
        inst = instance(rng)
        if inst is None:
            continue
        assert accepted(inst, jar), ("trace of the real code NOT accepted by the model", inst)
        ok += 1; events += len(inst["log"])
        if inst["log"] and ok % 4 == 0:                       # control: corrupt one label
            bad = list(inst["log"]); a, b, c = bad[-1]; bad[-1] = (a + 1, b, c)
            controls += 1; refused += not accepted(inst, jar, bad)
    assert refused == controls, "a corrupted trace was accepted"
    print(f"trace validation OK: {ok} traces of the real search ({events} settle events) accepted by the "
          f"TLA+ model; {refused} of {controls} corrupted traces refused")
