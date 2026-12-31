"""frr.py -- exact LFA / remote-LFA computation by "ball calculus" in the S-reduced quasi-metric.

Graphs: adj[u] = {v: w(u,v)} with positive integer weights, vertices 0..n-1.
Undirected graphs store both directions with equal weights; directed graphs must be
strongly connected.  All arithmetic is exact (Python ints).

Notation (router S):
  hout[v] = d(S,v), hin[v] = d(v,S)                     potentials
  w'(u,v) = w(u,v) + hout[u] - hout[v] >= 0             reduced cost (0 on shortest-path arcs)
  d'(X,v) = d(X,v) + hout[X] - hout[v]                  reduced distance
  slack(X,v) = d(X,S) + d(S,v) - d(X,v) = R_X - d'(X,v),  R_X = hin[X] + hout[X]
Ball theorem: X's shortest paths to D avoid every node of a set A of nodes on
shortest S-D paths  <=>  d'(X,D) < min_{a in A} d'(X,a).

Two implementations produce the same output dictionary:
  rfc_pipeline    textbook RFC 5286 / 7490 / 8102 procedure (one SPF per neighbour, one per PQ node)
  slack_pipeline  one SPF, one grouped sweep, one union-of-balls search per failure class
"""
import heapq
import bisect

INF = float("inf")


class Work:
    """Operation counters.  scan = arcs examined; full = full SPFs; trunc = truncated searches."""

    def __init__(self):
        self.full = 0
        self.trunc = 0
        self.scan = 0
        self.skipped = 0      # suffix searches avoided by the branch lemma

    def __repr__(self):
        return f"Work(full={self.full}, trunc={self.trunc}, scan={self.scan}, skipped={self.skipped})"


def reverse_graph(adj):
    radj = [dict() for _ in adj]
    for u, nb in enumerate(adj):
        for v, w in nb.items():
            radj[v][u] = w
    return radj


def spf(adj, src, wk=None):
    """Plain Dijkstra (the SPF of the RFCs)."""
    dist = [INF] * len(adj)
    dist[src] = 0
    pq = [(0, src)]
    scans = 0
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for v, w in adj[u].items():
            scans += 1
            nd = d + w
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    if wk is not None:
        wk.full += 1
        wk.scan += scans
    return dist


def spt_info(radj, S, h):
    """Primary next-hop sets and one fixed shortest-path tree.
    nh[v]   = frozenset of neighbours E of S with w(S,E) + d(E,v) = d(S,v)
    parent  = smallest-id tight predecessor;  top[v] = depth-1 ancestor;  br[v] = depth-2 ancestor (-1 if none)
    """
    n = len(radj)
    nh = [frozenset()] * n
    parent = [-1] * n
    top = [-1] * n
    br = [-1] * n
    intern = {}
    for v in sorted(range(n), key=lambda x: h[x]):
        if v == S:
            continue
        s = set()
        p = -1
        for u, w in radj[v].items():
            if h[u] + w == h[v]:
                if u == S:
                    s.add(v)
                else:
                    s |= nh[u]
                if p == -1 or u < p:
                    p = u
        fs = frozenset(s)
        nh[v] = intern.setdefault(fs, fs)
        parent[v] = p
        if p == S:
            top[v] = v
        else:
            top[v] = top[p]
            br[v] = v if parent[p] == S else br[p]
    return nh, parent, top, br


# ----------------------------------------------------------------------------------------
# the three search primitives (all are Dijkstra on the reduced graph, truncated at a radius)
# ----------------------------------------------------------------------------------------
def slack_row(adj, pot, src, radius, wk):
    """Truncated single-source search: {v: d'(src,v)} for all v with d'(src,v) < radius.
    (Equivalent in effect to IAC's incremental SPF after negating the link cost.)"""
    dist = {src: 0}
    pq = [(0, src)]
    scans = 0
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        pu = pot[u]
        for v, w in adj[u].items():
            scans += 1
            nd = d + w + pu - pot[v]
            if nd < radius and nd < dist.get(v, INF):
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    wk.trunc += 1
    wk.scan += scans
    return dist


def grouped_sweep(adj, pot, sources, radius, wk):
    """All truncated rows at once.  Sources that reach a vertex with the same reduced
    distance travel together as one bitmask (bit i <-> sources[i]).
    Returns groups[v] = [(l, mask), ...] with increasing l: d'(sources[i], v) = l for i in mask,
    and only pairs with l < radius[i] appear."""
    n = len(adj)
    order = sorted(range(len(sources)), key=lambda i: radius[i])
    rs = [radius[i] for i in order]
    suf = [0] * (len(order) + 1)
    for j in range(len(order) - 1, -1, -1):
        suf[j] = suf[j + 1] | (1 << order[j])
    settled = [0] * n
    groups = [[] for _ in range(n)]
    pend = [dict() for _ in range(n)]
    pq = []
    for i, s in enumerate(sources):
        if radius[i] > 0:
            if 0 not in pend[s]:
                pend[s][0] = 0
                heapq.heappush(pq, (0, pot[s], s))
            pend[s][0] |= 1 << i
    scans = 0
    while pq:
        l, _, v = heapq.heappop(pq)
        m = pend[v].pop(l, 0) & ~settled[v]
        if not m:
            continue
        settled[v] |= m
        g = groups[v]
        if g and g[-1][0] == l:
            g[-1] = (l, g[-1][1] | m)
        else:
            g.append((l, m))
        pv = pot[v]
        for z, w in adj[v].items():
            scans += 1
            nl = l + w + pv - pot[z]
            m2 = m & ~settled[z] & suf[bisect.bisect_right(rs, nl)]   # keep sources with radius > nl
            if m2:
                pz = pend[z]
                if nl in pz:
                    pz[nl] |= m2
                else:
                    pz[nl] = m2
                    heapq.heappush(pq, (nl, pot[z], z))   # ties: zero-cost arcs increase pot
    wk.trunc += 1
    wk.scan += scans
    return groups


def ball_union_search(adj, pot, seeds, K, wk, targets=None):
    """Union of balls with different radii = one multi-source search.
    seeds: {Y: b_Y >= 0}.  Returns {v: (label, Y)} with label = min_Y b_Y + d'(Y,v) < K
    (ties to the smaller Y).  Stops early once all `targets` are settled."""
    best = {}
    pq = [(b, y, y) for y, b in seeds.items() if b < K]
    heapq.heapify(pq)
    remaining = set(targets) if targets is not None else None
    scans = 0
    while pq:
        lab, src, v = heapq.heappop(pq)
        if v in best:
            continue
        best[v] = (lab, src)
        if remaining is not None:
            remaining.discard(v)
            if not remaining:
                break
        pv = pot[v]
        for z, w in adj[v].items():
            scans += 1
            if z in best:
                continue
            nl = lab + w + pv - pot[z]
            if nl < K:
                heapq.heappush(pq, (nl, src, z))
    wk.trunc += 1
    wk.scan += scans
    return best


def top_r_search(adj, pot, seeds, r, K, wk):
    """Rank-r distinct-source labels on the reduced graph, truncated at K.
    Returns best[v] = [(label, source), ...] (at most r, increasing)."""
    n = len(adj)
    best = [[] for _ in range(n)]
    have = [set() for _ in range(n)]
    pq = [(b, a, a) for a, b in seeds.items() if b < K]
    heapq.heapify(pq)
    scans = 0
    while pq:
        lab, a, v = heapq.heappop(pq)
        if a in have[v] or len(best[v]) >= r:
            continue
        have[v].add(a)
        best[v].append((lab, a))
        pv = pot[v]
        for z, w in adj[v].items():
            scans += 1
            if a in have[z] or len(best[z]) >= r:
                continue
            nl = lab + w + pv - pot[z]
            if nl < K:
                heapq.heappush(pq, (nl, a, z))
    wk.trunc += 1
    wk.scan += scans
    return best


# ----------------------------------------------------------------------------------------
# textbook RFC procedure
# ----------------------------------------------------------------------------------------
def _better(cur, margin, who):
    return cur is None or margin > cur[0] or (margin == cur[0] and who < cur[1])


def rfc_pipeline(adj, S, radj=None, undirected=True, cap=None):
    """RFC 5286 local LFAs, RFC 7490 link-protecting PQ sets, RFC 8102 node-protecting
    remote LFAs.  cap=None: forward SPF from every candidate PQ node (exhaustive).
    cap=16: the default subset rule of RFC 8102 Sec. 2.3.4."""
    wk = Work()
    n = len(adj)
    if radj is None:
        radj = adj if undirected else reverse_graph(adj)
    dS = spf(adj, S, wk)
    dSin = dS if undirected else spf(radj, S, wk)
    nbrs = sorted(adj[S])
    fwd = {N: spf(adj, N, wk) for N in nbrs}                       # RFC 5286: SPF per neighbour
    rev = fwd if undirected else {E: spf(radj, E, wk) for E in nbrs}   # RFC 7490: reverse SPF per neighbour
    nh, parent, top, br = spt_info(radj, S, dS)
    out = {"lfa": {}, "np": {}, "pq_link": {}, "pq_link_choice": {}, "pq_node": {}, "rnp": {}}

    for D in range(n):
        if D == S:
            continue
        for E in nh[D]:
            bl = bn = None
            for N in nbrs:
                if N == E:
                    continue
                dND = fwd[N][D]
                m = dSin[N] + dS[D] - dND                    # Inequality 1
                if m > 0 and _better(bl, m, N):
                    bl = (m, N)
                m = fwd[N][E] + fwd[E][D] - dND              # Inequality 3
                if m > 0 and _better(bn, m, N):
                    bn = (m, N)
            out["lfa"][(E, D)] = bl
            out["np"][(E, D)] = bn

    classes = {}       # remote LFAs are needed only where no node-protecting local LFA exists
    for D in range(n):
        if D == S:
            continue
        for E in nh[D]:
            if D != E and out["np"][(E, D)] is None:
                classes.setdefault((E, nh[D]), []).append(D)

    for E in nbrs:
        Q = [Y for Y in range(n) if rev[E][Y] < dSin[Y] + dS[E]]
        pl, pn = [], []
        for Y in Q:
            if Y == S or Y == E:
                continue
            if any(N != E and fwd[N][Y] < dSin[N] + dS[Y] for N in nbrs):
                pl.append(Y)
            if any(N != E and fwd[N][Y] < fwd[N][E] + fwd[E][Y] for N in nbrs):
                pn.append(Y)
        out["pq_link"][E] = frozenset(pl)
        out["pq_link_choice"][E] = min(((dS[Y], Y) for Y in pl), default=None)
        out["pq_node"][E] = frozenset(pn)

    used = set()
    for (E, H) in classes:
        used |= out["pq_node"][E]
    if cap is not None and len(used) > cap:
        active = {E for (E, H) in classes}
        cover = {Y: sum(1 for E in active if Y in out["pq_node"][E]) for Y in used}
        used = set(sorted(used, key=lambda Y: (-cover[Y], dS[Y], Y))[:cap])
    rows = {Y: spf(adj, Y, wk) for Y in sorted(used)}            # RFC 8102: forward SPF per PQ node
    for (E, H), dests in classes.items():
        cand = [Y for Y in out["pq_node"][E] if Y in rows]
        for D in dests:
            best = None
            for Y in cand:
                m = min(rev[Ep][Y] + fwd[Ep][D] - rows[Y][D] for Ep in H)
                if m > 0 and _better(best, m, Y):
                    best = (m, Y)
            out["rnp"][(E, D)] = best
    out["_n_pq_spf"] = len(rows)
    return out, wk


def pathwalk_pipeline(adj, S, generous=True, stats=None):
    """Third baseline (undirected graphs): our reading of the procedure of US Patent 9,225,629
    ("Efficient identification of node protection remote LFA target").  Local LFAs and PQ sets
    as in the RFC procedure; the forward SPF per PQ node is replaced by
      round 0   walk the reverse shortest path (towards E) from the PQ node closest to S and
                assign it to the unprotected destinations met on the way;
      round i   reverse SPF rooted at the closest still-unassigned destination D, choose a PQ node
                whose shortest path to D avoids the primary next hop(s), walk again.
    generous=True walks from every candidate in each round (more assignments per SPF than the
    single node of the patent's claim 1).  Existence of a remote LFA is exact; the witness is
    not margin-optimal.  Output: same dictionary, rnp[(E,D)] = (None, Y) or None."""
    wk = Work()
    n = len(adj)
    dS = spf(adj, S, wk)
    nbrs = sorted(adj[S])
    fwd = {N: spf(adj, N, wk) for N in nbrs}
    nh, parent, top, br = spt_info(adj, S, dS)
    out = {"lfa": {}, "np": {}, "pq_link": {}, "pq_link_choice": {}, "pq_node": {}, "rnp": {}}
    classes = {}
    for D in range(n):
        if D == S:
            continue
        for E in nh[D]:
            bl = bn = None
            for N in nbrs:
                if N == E:
                    continue
                dND = fwd[N][D]
                m = dS[N] + dS[D] - dND
                if m > 0 and _better(bl, m, N):
                    bl = (m, N)
                m = fwd[N][E] + fwd[E][D] - dND
                if m > 0 and _better(bn, m, N):
                    bn = (m, N)
            out["lfa"][(E, D)] = bl
            out["np"][(E, D)] = bn
            if D != E and bn is None:
                classes.setdefault((E, nh[D]), []).append(D)
    for E in nbrs:
        Q = [Y for Y in range(n) if fwd[E][Y] < dS[Y] + dS[E]]
        pl, pn = [], []
        for Y in Q:
            if Y == S or Y == E:
                continue
            if any(N != E and fwd[N][Y] < dS[N] + dS[Y] for N in nbrs):
                pl.append(Y)
            if any(N != E and fwd[N][Y] < fwd[N][E] + fwd[E][Y] for N in nbrs):
                pn.append(Y)
        out["pq_link"][E] = frozenset(pl)
        out["pq_link_choice"][E] = min(((dS[Y], Y) for Y in pl), default=None)
        out["pq_node"][E] = frozenset(pn)

    def walk(Y, root, row, todo, res):
        """Follow tight arcs from Y towards root (reverse shortest path), assigning Y."""
        v = Y
        seen = walk.seen
        while v != root and v not in seen:
            seen.add(v)
            if v in todo:
                todo.discard(v)
                res[v] = Y
            nxt = -1
            for u, w in adj[v].items():
                wk.scan += 1
                if row[u] + w == row[v] and (nxt == -1 or u < nxt):
                    nxt = u
            v = nxt
        if v == root and root in todo:
            todo.discard(root)
            res[root] = Y

    for (E, H), dests in classes.items():
        cand = sorted(out["pq_node"][E], key=lambda Y: (dS[Y], Y))
        res = {}
        todo = set(dests)
        if cand and len(H) == 1:
            walk.seen = set()
            for Y in (cand if generous else cand[:1]):
                walk(Y, E, fwd[E], todo, res)
        rounds = 0
        for D in sorted(dests, key=lambda v: (dS[v], v)):
            if D not in todo:
                continue
            if not cand:
                todo.discard(D)
                continue
            rounds += 1
            row = spf(adj, D, wk)                       # reverse SPF rooted at D
            QD = [Y for Y in cand if all(row[Y] < fwd[Ep][Y] + fwd[Ep][D] for Ep in H)]
            if not QD:
                todo.discard(D)
                continue
            walk.seen = set()
            for Y in (QD if generous else QD[:1]):
                walk(Y, D, row, todo, res)
            assert D not in todo
        if stats is not None:
            stats.append(rounds)                        # sequential reverse SPFs of this failure class
        for D in dests:
            Y = res.get(D)
            out["rnp"][(E, D)] = (None, Y) if Y is not None else None
    return out, wk


# ----------------------------------------------------------------------------------------
# slack pipeline
# ----------------------------------------------------------------------------------------
def _bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def slack_pipeline(adj, S, radj=None, undirected=True, rows="grouped", contract="margin"):
    """Same output as rfc_pipeline(cap=None).
    rows     'grouped' (one word-parallel sweep) or 'single' (one truncated search per neighbour)
    contract 'margin'  best-margin witnesses everywhere (identical to rfc_pipeline)
             'exists'  rnp gives (None, Y) with a valid Y; searches are skipped where the
                       branch lemma already supplies a witness (undirected only)"""
    wk = Work()
    n = len(adj)
    if radj is None:
        radj = adj if undirected else reverse_graph(adj)
    hout = spf(adj, S, wk)
    hin = hout if undirected else spf(radj, S, wk)
    nbrs = sorted(adj[S])
    k = len(nbrs)
    bit = {N: i for i, N in enumerate(nbrs)}
    R = [hin[N] + hout[N] for N in nbrs]
    nh, parent, top, br = spt_info(radj, S, hout)

    def rows_of(graph, pot):
        if rows == "grouped":
            return grouped_sweep(graph, pot, nbrs, R, wk)
        groups = [[] for _ in range(n)]
        tmp = [dict() for _ in range(n)]
        for i, N in enumerate(nbrs):
            for v, l in slack_row(graph, pot, N, R[i], wk).items():
                tmp[v][l] = tmp[v].get(l, 0) | (1 << i)
        for v in range(n):
            groups[v] = sorted(tmp[v].items())
        return groups

    G = rows_of(adj, hout)                      # G[v]: d'(N,v) for the N that have positive slack at v
    C = G if undirected else rows_of(radj, hin)  # C[Y]: reduced reverse distances, i.e. Q-space membership

    def lookup(groups_v, i):
        for l, m in groups_v:
            if (m >> i) & 1:
                return l
        return None

    # dpn[i][E] = d'(N_i, E) for neighbours E (R_i if no positive slack)
    dpn = [dict() for _ in range(k)]
    for E in nbrs:
        for l, m in G[E]:
            for i in _bits(m):
                dpn[i][E] = l
    rowmask = [0] * n
    for v in range(n):
        mm = 0
        for l, m in G[v]:
            mm |= m
        rowmask[v] = mm

    out = {"lfa": {}, "np": {}, "pq_link": {}, "pq_link_choice": {}, "pq_node": {}, "rnp": {}}

    # ---- local LFAs: ball membership tests on the groups at D
    classes = {}
    for D in range(n):
        if D == S:
            continue
        gD = G[D]
        for E in nh[D]:
            ie = bit[E]
            bl = bn = None
            for l, m in gD:
                for i in _bits(m & ~(1 << ie)):
                    N = nbrs[i]
                    mg = R[i] - l                               # slack_S(N,D) > 0
                    if _better(bl, mg, N):
                        bl = (mg, N)
                    mg = dpn[i].get(E, R[i]) - l                # slack_E(N,D) = d'(N,E) - d'(N,D)
                    if mg > 0 and _better(bn, mg, N):
                        bn = (mg, N)
            out["lfa"][(E, D)] = bl
            out["np"][(E, D)] = bn
            if D != E and bn is None:
                classes.setdefault((E, nh[D]), []).append(D)

    # ---- Q-space lists from the (reverse) groups; PQ sets by slack arithmetic only
    Qlist = [[] for _ in range(k)]
    for Y in range(n):
        if Y == S:
            continue
        for l, m in C[Y]:
            for i in _bits(m):
                Qlist[i].append((Y, l))
    zsorted = []                                                 # per E: slack(N,E) ascending over N != E
    for E in nbrs:
        zsorted.append(sorted((R[i] - dpn[i].get(E, R[i]), i) for i in range(k) if nbrs[i] != E))
    dfe = [None] * k                                             # dfe[ie][Y] = d'(E,Y) forward (only if needed)
    for ie, E in enumerate(nbrs):
        emask = 1 << ie
        pl, pn = [], []
        for Y, _l in Qlist[ie]:
            if Y == E:
                continue
            rm = rowmask[Y] & ~emask
            if rm:
                pl.append(Y)
            # node-protecting extended P-space: exists N != E with
            #   slack(N,Y) - slack(N,E) > slack(E,Y) - R_E   (= -d'(E,Y))
            le = lookup(G[Y], ie)
            t = -(le if le is not None else R[ie])
            ok = False
            for sNE, i in zsorted[ie]:                           # N without positive slack at Y
                if (rm >> i) & 1:
                    continue
                ok = -sNE > t
                break
            if not ok:
                for l, m in G[Y]:
                    for i in _bits(m & ~emask):
                        if (R[i] - l) - (R[i] - dpn[i].get(E, R[i])) > t:
                            ok = True
                            break
                    if ok:
                        break
            if ok:
                pn.append(Y)
        out["pq_link"][E] = frozenset(pl)
        out["pq_link_choice"][E] = min(((hout[Y], Y) for Y in pl), default=None)
        out["pq_node"][E] = frozenset(pn)

    # ---- RFC 8102 suffix: one union-of-balls search per failure class (E, primary set H)
    def red_to(Y, Ep):                                           # d'(Y,E') = d(Y,E') + hout[Y] - hout[E']
        l = lookup(C[Y], bit[Ep])
        dYE = (l - hin[Ep] + hin[Y]) if l is not None else hin[Y] + hout[Ep]
        return dYE + hout[Y] - hout[Ep]

    for (E, H), dests in classes.items():
        cand = out["pq_node"][E]
        if not cand:
            for D in dests:
                out["rnp"][(E, D)] = None
            continue
        need = dests
        if contract == "exists" and undirected and len(H) == 1:
            inbr = {}
            for Y in cand:
                if top[Y] == E and br[Y] != -1:
                    b = br[Y]
                    key = (hout[Y], Y)
                    if b not in inbr or key < inbr[b]:
                        inbr[b] = key
            need = []
            for D in dests:
                w_ = inbr.get(br[D])
                if w_ is not None:
                    out["rnp"][(E, D)] = (None, w_[1])          # branch lemma: valid without any search
                else:
                    need.append(D)
            if not need:
                wk.skipped += 1
                continue
        rho = {Y: min(red_to(Y, Ep) for Ep in H) for Y in cand}
        K = max(rho.values())
        best = ball_union_search(adj, hout, {Y: K - r for Y, r in rho.items()}, K, wk, targets=need)
        for D in need:
            b = best.get(D)
            if b is None:
                out["rnp"][(E, D)] = None
            elif contract == "exists":
                out["rnp"][(E, D)] = (None, b[1])
            else:
                out["rnp"][(E, D)] = (K - b[0], b[1])
    return out, wk


def best_lfa_one_search(adj, S, wk=None):
    """Undirected graphs.  Best-margin LFC alternate for every (primary E, destination D)
    with ONE rank-2 search, independent of the degree of S."""
    wk = wk or Work()
    h = spf(adj, S, wk)
    nbrs = sorted(adj[S])
    Cc = max(2 * h[N] for N in nbrs)
    lab = top_r_search(adj, h, {N: Cc - 2 * h[N] for N in nbrs}, 2, Cc, wk)
    nh, _, _, _ = spt_info(adj, S, h)
    out = {}
    for D in range(len(adj)):
        if D == S:
            continue
        for E in nh[D]:
            res = None
            for l, N in lab[D]:
                if N != E:
                    res = (Cc - l, N)
                    break
            out[(E, D)] = res
    return out, wk


# ----------------------------------------------------------------------------------------
# hop-count networks: the row phase needs no heap and no neighbour SPF at all
# ----------------------------------------------------------------------------------------
def hop_masks(adj, S, wk=None):
    """Unit weights, undirected.  One BFS from S and two OR-passes over the edges.
    Returns (h, order, m0, m1, adjmask) with bit i <-> i-th neighbour of S (sorted):
      m0[v] = primary next hops of v                      (reduced distance 0)
      m1[v] = LFC-valid neighbours for v, RFC 5286 Ineq. 1 (reduced distance <= 1:
              descending path with at most one same-level edge)
    Node protection (Ineq. 3) for primary E and destination D != E:
      NP set = (m0[D] | (m1[D] & ~adjmask[E])) & ~bit(E)."""
    n = len(adj)
    nbrs = sorted(adj[S])
    bit = {N: 1 << i for i, N in enumerate(nbrs)}
    h = [-1] * n
    h[S] = 0
    order = [S]
    scans = 0
    for u in order:                              # BFS
        for v in adj[u]:
            scans += 1
            if h[v] < 0:
                h[v] = h[u] + 1
                order.append(v)
    m0 = [0] * n
    m1 = [0] * n
    for v in order[1:]:                          # pass 1: next-hop sets, in BFS order
        if h[v] == 1:
            m0[v] = bit[v]
        else:
            acc = 0
            for u in adj[v]:
                scans += 1
                if h[u] == h[v] - 1:
                    acc |= m0[u]
            m0[v] = acc
    for v in order[1:]:                          # pass 2: at most one same-level edge
        acc = m0[v]
        hv = h[v]
        for u in adj[v]:
            scans += 1
            hu = h[u]
            if hu == hv:
                acc |= m0[u]
            elif hu == hv - 1:
                acc |= m1[u]
        m1[v] = acc
    adjmask = {}
    for E in nbrs:
        am = 0
        for u in adj[E]:
            if u in bit:
                am |= bit[u]
        adjmask[E] = am
    if wk is not None:
        wk.full += 1
        wk.scan += scans
    return h, order, m0, m1, adjmask
