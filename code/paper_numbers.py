"""Are the measured numbers printed in the paper the numbers in the measurement files?

  python3 -I code/paper_numbers.py check RESULTS_DIR PAPER.tex
      Recomputes, from the files in RESULTS_DIR, every cell of the ten tables of the paper that hold
      measurements, and the headline figures of the abstract and of the claims table, and compares
      them with the LaTeX source.  A printed number must be a rounding of the measured one.
  python3 -I code/paper_numbers.py compare SHIPPED_DIR REGENERATED_DIR
      Compares two sets of measurement files (the ones shipped and the ones a new run produced).
      Columns that hold wall-clock times are left out; everything else must be identical.

Rounding rule: a printed number with d decimals agrees with a measured value v if
|printed - v| <= 0.5 * 10^-d (plus the rounding of v itself when v is read from a summary file that
already rounded it).  A figure that the text introduces with "about" must be within 10 per cent.  Wall-clock times in the tables are not compared: they depend on the machine.
Standard library only.
"""
import csv, math, os, re, statistics, sys


# ------------------------------------------------------------------------------------------- tools
class Report:
    def __init__(self):
        self.ok, self.bad, self.skipped = 0, [], 0

    def same(self, where, printed, value, vdec=None):
        """printed: text of the paper; value: measured number; vdec: decimals of value if it was rounded."""
        t = re.sub(r"\\textbf\{([^}]*)\}", r"\1", printed)
        t = t.replace("{,}", "").replace(",", "").replace("$", "").replace("\\%", "").replace("\\,", "")
        t = t.replace("+", "").strip()
        try:
            p = float(t)
        except ValueError:
            self.bad.append(f"{where}: cannot read '{printed.strip()}' as a number (measured {value})")
            return
        d = len(t.split(".")[1]) if "." in t else 0
        tol = 0.5 * 10 ** -d + (0.5 * 10 ** -vdec if vdec is not None and vdec > d else 0) + 1e-9
        if vdec is not None and vdec <= d:
            tol = 1e-9 + (0.5 * 10 ** -vdec if vdec < d else 0)
        if abs(p - value) <= tol:
            self.ok += 1
        else:
            self.bad.append(f"{where}: paper says {printed.strip()}, measured {value}")


    def about(self, where, printed, value):
        """A figure that the paper introduces with 'about': within 10 per cent of the measured value."""
        if abs(float(printed) - value) <= 0.10 * abs(value):
            self.ok += 1
        else:
            self.bad.append(f"{where}: paper says about {printed}, measured {value}")


def table_rows(tex, label):
    """Data rows of the table with this label: lists of cells, in order."""
    m = [t for t in re.findall(r"\\begin\{table\}.*?\\end\{table\}", tex, re.S) if "\\label{%s}" % label in t]
    assert len(m) == 1, label
    body = m[0].split("\\midrule", 1)[1].split("\\bottomrule")[0]
    rows = []
    for line in body.split("\\\\"):
        line = re.sub(r"\\(midrule|addlinespace|cmidrule\([^)]*\)\{[^}]*\})", "", line).strip()
        if line and "\\multicolumn{5}{@{}l}" not in line:
            rows.append([c.strip() for c in line.split("&")])
    return rows, m[0]


def sentence(R, text, pattern, what):
    """The match of a sentence of the paper that quotes measured numbers; a missing sentence is reported."""
    m = re.search(pattern, text, re.S)
    if not m:
        R.bad.append(f"{what}: sentence not found in the paper")
    return m


def dec(s):
    return len(s.split(".")[1]) if "." in s else 0


def lines_of(path, mode):
    return [l for l in open(path).read().split("\n") if l.startswith("[%s]" % mode)]


def grab(line, pattern):
    """All groups of the pattern in the line, as (float, decimals)."""
    m = re.search(pattern, line)
    assert m, (pattern, line[:120])
    return [(float(g.replace(",", "")), dec(g)) for g in m.groups()]


# ------------------------------------------------------------------------------------------ tables
def t_real(res, tex, R):
    rows, _ = table_rows(tex, "tab:real")
    data = list(csv.DictReader(open(os.path.join(res, "pipeline_real.csv"))))
    stats = {}
    for mode in ("geo", "hop"):
        sel = [r for r in data if r["weights"] == mode]
        n = sum(int(r["routers"]) for r in sel)
        u = lambda r, x: int(r["scan_" + x]) / (2 * int(r["m"]))
        walk = lambda r: min(u(r, "walk"), u(r, "walk1"))
        cols = [lambda r: u(r, "rfc"), lambda r: u(r, "rfc16"), walk, lambda r: u(r, "single"),
                lambda r: u(r, "grouped"), lambda r: u(r, "exists")]
        grouped = cols[4]
        stats[mode] = dict(
            routers=n, units=[sum(f(r) for r in sel) / n for f in cols],
            geo=[math.exp(sum(math.log(f(r) / grouped(r)) for r in sel) / len(sel)) for f in cols[:3]],
            top=[max(f(r) / grouped(r) for r in sel) for f in cols[:3]],
            lost=sum(1 for r in sel if int(r["np_rlfa_cap16"]) < int(r["np_rlfa_exhaustive"])) / len(sel))
    for i, mode in enumerate(("geo", "hop")):
        for c in range(6):
            R.same(f"tab:real units {mode} col {c + 1}", rows[i][c + 1], stats[mode]["units"][c])
        for c in range(3):
            R.same(f"tab:real geo-mean {mode} col {c + 1}", rows[2 + i][c + 1], stats[mode]["geo"][c])
    for c in range(3):
        a, b = rows[4][c + 1].split("/")
        R.same(f"tab:real largest ratio geo col {c + 1}", a, stats["geo"]["top"][c])
        R.same(f"tab:real largest ratio hop col {c + 1}", b, stats["hop"]["top"][c])
    R.skipped += 12                                            # two rows of Python times
    return stats


def t_large(res, tex, R):
    rows, _ = table_rows(tex, "tab:large")
    data = list(csv.DictReader(open(os.path.join(res, "pipeline_large.csv"))))
    assert len(rows) == len(data) == 16
    ratios = []
    for row, r in zip(rows, data):
        k, arcs = int(r["routers"]), 2 * int(r["m"])
        u = lambda x: int(r["scan_" + x]) / arcs / k
        where = f"tab:large {r['topology']} {r['weights']}"
        assert row[1] == r["weights"], where
        R.same(where + " n", row[2], int(r["n"]))
        R.same(where + " m", row[3], int(r["m"]))
        R.same(where + " RFC", row[4], u("rfc"))
        R.same(where + " cap-16", row[5], u("rfc16"))
        R.same(where + " walk", row[6], min(u("walk"), u("walk1")))
        R.same(where + " margin", row[7], u("grouped"))
        R.same(where + " any", row[8], u("exists"))
        R.same(where + " lost", row[11], int(r["np_rlfa_exhaustive"]) - int(r["np_rlfa_cap16"]))
        R.skipped += 2
        ratios.append(u("rfc") / u("grouped"))
    return ratios


def t_inc(res, tex, R):
    rows, whole = table_rows(tex, "tab:inc")
    out = {}
    for b, mode in enumerate(("geo", "hop")):
        L = lines_of(os.path.join(res, "incremental_summary.txt"), mode)
        head = grab(L[0], r"ours ([\d.]+), RFC trees ([\d.]+); stored labels: ours (\d+), RFC trees (\d+)")
        out[mode] = dict(labels=(head[2][0], head[3][0]), ours=[], rfc=[], scratch=[])
        for i, ev in enumerate(("link_down", "link_up", "node_down", "node_up")):
            line = [l for l in L if ev in l][0]
            g = grab(line, r"events\s+(\d+) \| scratch RFC\s+([\d.]+) ours\s+([\d.]+) \| incremental RFC trees\s+"
                           r"([\d.]+) .*?\| incremental ours\s+([\d.]+) .*?\| ours median ([\d.]+) p90 [\d.]+ max "
                           r"([\d.]+) \| RFC-inc median ([\d.]+) p90 [\d.]+ max ([\d.]+)")
            n, srfc, sours, irfc, iours, omed, omax, rmed, rmax = g
            row = rows[4 * b + i]
            where = f"tab:inc {mode} {ev}"
            if mode == "geo":
                R.same(where + " events", re.search(r"\(([\d,]+)\)", row[0]).group(1), n[0])
            for name, cell, v in (("RFC recomputed", 1, srfc), ("ours recomputed", 2, sours), ("RFC mean", 3, irfc),
                                  ("RFC median", 4, rmed), ("RFC max", 5, rmax), ("ours mean", 6, iours),
                                  ("ours median", 7, omed), ("ours max", 8, omax)):
                R.same(f"{where} {name}", row[cell], v[0], v[1])
            out[mode]["ours"].append(iours[0]); out[mode]["rfc"].append(irfc[0]); out[mode]["scratch"].append(srfc[0])
    cap = sentence(R, whole, r"Stored\s+labels: ([\d,]+) for our state against ([\d,]+)", "tab:inc caption")
    if cap:
        R.same("tab:inc caption, our labels", cap.group(1), out["geo"]["labels"][0])
        R.same("tab:inc caption, RFC labels", cap.group(2), out["geo"]["labels"][1])
    return out


def t_tilfa(res, tex, R):
    rows, whole = table_rows(tex, "tab:tilfa")
    out = {}
    for i, mode in enumerate(("geo", "hop")):
        L = lines_of(os.path.join(res, "tilfa_summary.txt"), mode)
        head = grab(L[0], r"routers (\d+) \| ours ([\d.]+) SPF units \(\+ ([\d.]+) n path steps\) \| direct "
                          r"evaluation ([\d.]+) SPF runs \| oracle-checked routers (\d+)")
        seg = r"(\d+) repair paths, segments 0/1/2/3/4\+: ([\d.]+)% ([\d.]+)% ([\d.]+)% ([\d.]+)% ([\d.]+)%"
        link, node = grab(L[1], seg), grab(L[2], seg)
        row = rows[i]
        R.same(f"tab:tilfa {mode} ours", row[1], *head[1])
        R.same(f"tab:tilfa {mode} direct", row[2], *head[3])
        for c in range(3):
            R.same(f"tab:tilfa {mode} link {c} segments", row[3 + c], *link[1 + c])
        R.same(f"tab:tilfa {mode} node 0 segments", row[6], *node[1])
        R.same(f"tab:tilfa {mode} node 1 segment", row[7], *node[2])
        R.same(f"tab:tilfa {mode} node 2 or more", row[8], node[3][0] + node[4][0] + node[5][0], 2)
        out[mode] = dict(routers=head[0][0], ours=head[1][0], checked=head[4][0], steps=head[2][0],
                         three=node[4][0] + node[5][0])
    cap = sentence(R, whole, r"\(every router, ([\d,]+) routers\)", "tab:tilfa caption, routers")
    if cap:
        R.same("tab:tilfa caption, routers", cap.group(1), out["geo"]["routers"])
    cap = sentence(R, whole, r"three or more segments in ([\d.]+)\\% \(geographic\) and\s+([\d.]+)\\% \(hop\)",
                   "tab:tilfa caption, three or more segments")
    if cap:
        R.same("tab:tilfa caption, three or more, geo", cap.group(1), out["geo"]["three"], 2)
        R.same("tab:tilfa caption, three or more, hop", cap.group(2), out["hop"]["three"], 2)
    return out


def t_whatif(res, tex, R):
    rows, whole = table_rows(tex, "tab:whatif")
    out = {}
    for i, mode in enumerate(("geo", "hop")):
        L = lines_of(os.path.join(res, "whatif_summary.txt"), mode)
        head = grab(L[0], r"routers (\d+) \| failures tabulated (\d+) .*?state ([\d.]+), tables ([\d.]+) "
                          r"\(median ([\d.]+), max \d+\); ratio tables/state mean ([\d.]+)")
        size = grab(L[1], r"output entries ([\d.]+) ")
        allf = [l for l in L if "all failures" in l][0]
        a = grab(allf, r"entries to patch: mean ([\d.]+) median (\d+) p90 (\d+) p99 (\d+) max (\d+); alternates "
                       r"only: mean ([\d.]+); no change at all in ([\d.]+)% \| state labels to patch: mean "
                       r"([\d.]+) \| arc scans per failure: recomputation ([\d.]+), update routine ([\d.]+)")
        c = 1 + 2 * i
        R.same(f"tab:whatif {mode} state", rows[0][c], *head[2])
        R.same(f"tab:whatif {mode} tables mean", rows[1][c], *head[3])
        R.same(f"tab:whatif {mode} tables median", rows[1][c + 1], *head[4])
        R.same(f"tab:whatif {mode} table size", rows[2][c], *size[0])
        R.same(f"tab:whatif {mode} recomputation", rows[3][c], *a[8])
        R.same(f"tab:whatif {mode} update", rows[4][c], *a[9])
        R.same(f"tab:whatif {mode} patch mean", rows[5][c], *a[0])
        R.same(f"tab:whatif {mode} patch median", rows[5][c + 1], *a[1])
        R.same(f"tab:whatif {mode} alternates", rows[6][c], *a[5])
        R.same(f"tab:whatif {mode} no change", rows[7][c], *a[6])
        out[mode] = dict(routers=head[0][0], failures=head[1][0], ratio=head[5][0], patch=a[0][0],
                         p90=a[2][0], p99=a[3][0], top=a[4][0], state=a[7][0])
    cap = sentence(R, whole, r"([\d,]+) routers, ([\d,]+) tabulated failures", "tab:whatif caption")
    if cap:
        R.same("tab:whatif caption, routers", cap.group(1), out["geo"]["routers"])
        R.same("tab:whatif caption, failures", cap.group(2), out["geo"]["failures"])
    cap = sentence(R, whole, r"of the patch size are (\d+) and (\d+) entries; the largest patch has ([\d,]+)\.  If "
                             r"the\s+state is patched as well,\s+(\d+) \((\d+)\) labels", "tab:whatif caption, percentiles")
    if cap:
        for g, v in zip(cap.groups(), (out["geo"]["p90"], out["geo"]["p99"], out["geo"]["top"])):
            R.same("tab:whatif caption, percentiles", g, v)
        R.same("tab:whatif caption, state labels geo", cap.group(4), out["geo"]["state"], 1)
        R.same("tab:whatif caption, state labels hop", cap.group(5), out["hop"]["state"], 1)
    return out


def t_batch(res, tex, R):
    rows, _ = table_rows(tex, "tab:batch")
    for b, mode in enumerate(("geo", "hop")):
        L = lines_of(os.path.join(res, "batch_summary.txt"), mode)
        for i, ev in enumerate((1, 2, 4, 8, 16)):
            line = [l for l in L if re.match(r"\[%s\]\s+%d \|" % (mode, ev), l)][0]
            g = grab(line, r"\]\s+\d+ \|\s+(\d+) \|\s+([\d.]+)\s+([\d.]+)\s+[\d.]+\s+([\d.]+) \|\s+([\d.]+)\s+"
                           r"([\d.]+)\s+[\d.]+\s+([\d.]+) \|")
            row = rows[5 * b + i]
            assert row[0].split(",")[0].strip() == str(ev), row
            for name, cell, v in zip(("batches", "ours one update", "ours per event", "ours recomputed",
                                      "RFC one update", "RFC per event", "RFC recomputed"), row[1:], g):
                R.same(f"tab:batch {mode} {ev} events, {name}", cell, *v)
    # the sentences of the paragraph "Cost" of Section 5.6 and of the limitations
    num = r"(\d+(?:\.\d+)?)"
    T = {mode: {} for mode in ("geo", "hop")}        # size -> the figures of the two lines of that size
    for mode in T:
        for l in lines_of(os.path.join(res, "batch_summary.txt"), mode):
            m = re.match(r"\[\w+\]\s+(\d+) \|\s+\d+ \|" + r"\s+([\d.]+)" * 4 + r" \|" + r"\s+([\d.]+)" * 4
                         + r" \|\s+([\d.]+)%", l)
            if m:
                T[mode].setdefault(int(m.group(1)), {}).update(
                    zip(("o1", "oseq", "og", "or", "r1", "rseq", "rg", "rr", "le"), map(float, m.groups()[1:])))
            m = re.search(r"against update, (\d+) events: ours cheaper %s%%, equal %s%%, RFC trees cheaper %s%% \| "
                          r"dearest update: ours %s, RFC trees %s \| ours: one update saves %s%% against per "
                          r"event, guarded costs (-?[\d.]+)%% more" % ((num,) * 6), l)
            if m:
                T[mode].setdefault(int(m.group(1)), {}).update(
                    zip(("less", "eq", "more", "omax", "rmax", "save", "guard"), map(float, m.groups()[1:])))
            m = re.search(r"all batches of 1 to 16 events: RFC trees cheaper in %s%%" % num, l)
            if m:
                T[mode]["rfc_cheaper"] = float(m.group(1))
    G, H = T["geo"], T["hop"]
    m = sentence(R, tex, r"costs (\d+), (\d+), (\d+) and (\d+)\\% less than\s+one update per event for 2, 4, 8 "
                 r"and 16 events \(geographic costs\), and it was cheaper or equal in (\d+) to\s+(\d+)\\%",
                 "batches: saving of one update")
    if m:
        for g, ev in zip(m.groups()[:4], (2, 4, 8, 16)):
            R.same(f"batches, saving at {ev} events", g, G[ev]["save"], 1)
        R.same("batches, cheaper or equal, lowest", m.group(5), min(G[ev]["le"] for ev in (2, 4, 8, 16)), 1)
        R.same("batches, cheaper or equal, highest", m.group(6), max(G[ev]["le"] for ev in (2, 4, 8, 16)), 1)
    m = sentence(R, tex, r"our state costs %s, %s, %s, %s and %s SPF units and the RFC trees %s, %s, %s, %s\s+"
                 r"and %s, a ratio of %s rising to %s" % ((num,) * 12), "batches: better of the two ways")
    if m:
        best = lambda a, b: [min(G[ev][a], G[ev][b]) for ev in (1, 2, 4, 8, 16)]
        ours, rfc = best("o1", "or"), best("r1", "rr")
        for g, v in zip(m.groups()[:10], ours + rfc):
            R.same("batches, better of update and recomputation", g, v, 2)
        R.same("batches, ratio at 1 event", m.group(11), rfc[0] / ours[0])
        R.same("batches, ratio at 16 events", m.group(12), rfc[4] / ours[4])
    m = sentence(R, tex, r"cheaper in (\d+)\\% of the single events and (\d+)\\% of the 8-event batches, equal\s+"
                 r"in (\d+)\\% and ([\d.]+)\\% \(mostly events that change nothing\), and dearer in the remaining "
                 r"(\d+)\\% and (\d+)\\%", "batches: update against update")
    if m:
        for g, v in zip(m.groups(), (G[1]["less"], G[8]["less"], G[1]["eq"], G[8]["eq"], G[1]["more"], G[8]["more"])):
            R.same("batches, update against update", g, v, 1)
    m = sentence(R, tex, r"events that cost up to (\d+) SPF units where ours stays below (\d+)",
                 "batches: dearest single event")
    if m:
        R.same("batches, dearest single event, RFC trees", m.group(1), G[1]["rmax"], 1)
        if not G[1]["omax"] < float(m.group(2)) <= G[1]["omax"] + 1:
            R.bad.append(f"batches, dearest single event: paper says below {m.group(2)}, measured {G[1]['omax']}")
        else:
            R.ok += 1
    m = sentence(R, tex, r"guarded update costs (\d+) to (\d+)\\% more than the plain update", "batches: guard")
    if m:
        R.same("batches, guard, lowest", m.group(1), min(G[ev]["guard"] for ev in (1, 2, 4, 8)), 1)
        R.same("batches, guard, highest", m.group(2), max(G[ev]["guard"] for ev in (1, 2, 4, 8)), 1)
    m = sentence(R, tex, r"than the guard \(%s against %s units at 4 events\); with hop counts the guard is "
                 r"cheaper than recomputing\s+up to 4 events \(%s against %s units\) and dearer at 8 \(%s against "
                 r"%s\)" % ((num,) * 6), "batches: guard against the plain rule")
    if m:
        for g, v in zip(m.groups(), (G[4]["or"], G[4]["og"], H[4]["og"], H[4]["or"], H[8]["og"], H[8]["or"])):
            R.same("batches, guard against the plain rule", g, v, 2)
    m = sentence(R, tex, r"RFC trees are cheaper in (\d+)\\% of the batches with geographic costs and (\d+)\\% "
                 r"with hop counts", "batches: share where the RFC trees are cheaper")
    if m:
        R.same("batches, RFC trees cheaper, geo", m.group(1), G["rfc_cheaper"], 1)
        R.same("batches, RFC trees cheaper, hop", m.group(2), H["rfc_cheaper"], 1)
    # link events only: the figures quoted in Appendix H and the largest move against the mixed events
    move = 0.0
    for mode in ("geo", "hop"):
        for l in lines_of(os.path.join(res, "batch_links_summary.txt"), mode):
            mm = re.match(r"\[\w+\]\s+(\d+) \|\s+\d+ \|" + r"\s+([\d.]+)" * 4 + r" \|" + r"\s+([\d.]+)" * 4, l)
            if mm and int(mm.group(1)) <= 16:
                v = dict(zip(("o1", "oseq", "og", "or", "r1", "rseq", "rg", "rr"), map(float, mm.groups()[1:])))
                T[mode][int(mm.group(1))]["links"] = v
                move = max(move, *(abs(v[c] / T[mode][int(mm.group(1))][c] - 1)
                                   for c in ("o1", "oseq", "or", "r1", "rseq", "rr")))
    m = sentence(R, tex, (r"by at most (\d+)\\%: one update costs N, N, N, N and N SPF units for 1 to 16 "
                          r"events against\s+N to N for our recomputation, and for the RFC trees N, N, N, N and N "
                          r"against N to\s+N").replace("N", num), "batches: link events only")
    if m:
        Lk = [G[ev]["links"] for ev in (1, 2, 4, 8, 16)]
        if 100 * move > float(m.group(1)):
            R.bad.append(f"batches, link events only: paper says at most {m.group(1)}%, measured {100 * move:.1f}%")
        else:
            R.ok += 1
        vals = ([v["o1"] for v in Lk] + [min(v["or"] for v in Lk), max(v["or"] for v in Lk)]
                + [v["r1"] for v in Lk] + [min(v["rr"] for v in Lk), max(v["rr"] for v in Lk)])
        for g, v in zip(m.groups()[1:], vals):
            R.same("batches, link events only", g, v, 2)
    m = sentence(R, tex, r"rarer than link events the figures move by at most (\d+)\\%",
                 "batches: event mix, main text")
    if m and 100 * move > float(m.group(1)):
        R.bad.append(f"batches, event mix: paper says at most {m.group(1)}%, measured {100 * move:.1f}%")


def t_local(res, tex, R):
    rows, _ = table_rows(tex, "tab:local")
    data = [r for r in csv.DictReader(open(os.path.join(res, "local_lfa.csv")))
            if r["graph"] in ("gnm-2000-32", "ba-5000-8")]
    assert len(rows) == len(data) == 6
    for row, r in zip(rows, data):
        where = f"tab:local {r['graph']} W={r['W']}"
        R.same(where + " W", row[1], int(r["W"]))
        R.same(where + " degree", row[2], float(r["avg_degree"]), 0)
        for name, cell in (("rfc", 3), ("rows", 4), ("grouped", 5), ("rank2", 6), ("hop", 7)):
            if r["spf_units_" + name]:
                R.same(f"{where} {name}", row[cell], float(r["spf_units_" + name]), 1)
        R.skipped += 3


def t_parallel(res, tex, R):
    rows, _ = table_rows(tex, "tab:parallel")
    data = list(csv.DictReader(open(os.path.join(res, "parallel_model.csv"))))
    names = {"225 real topologies": "real225-geo", "Gabriel, 500 nodes": "gabriel/500/0-geo",
             "Europe backbone": "backbone/europe-geo", "Americas backbone": "backbone/americas-geo"}
    col = {"RFC exhaustive": "rfc_exhaustive", "RFC cap 16": "rfc_cap16", "path walk": "path_walk",
           "this paper": "slack_best_variant"}
    inst = None
    for row in rows:
        inst = names[row[0]] if row[0] else inst
        sel = [r for r in data if r["instances"] == inst]
        assert [r["cores"] for r in sel] == ["1", "2", "4", "8", "16", "64", "inf"], inst
        for cell, r in zip(row[2:], sel):
            R.same(f"tab:parallel {inst} {row[1]} P={r['cores']}", cell, float(r[col[row[1]]]), 2)


def t_all(res, tex, R):
    rows, whole = table_rows(tex, "tab:allmethods")
    out = {}
    for mode in ("geo", "hop"):
        L = lines_of(os.path.join(res, "baselines_summary.txt"), mode)
        g = grab(L[0], r"routers (\d+) mean degree ([\d.]+) \| local LFAs, SPF units per router: RFC 5286 ([\d.]+), "
                       r"first-hop labels \(US 7,830,786\) ([\d.]+), IAC ([\d.]+), grouped sweep \(this paper\) "
                       r"([\d.]+); .*?fixed runs \(US 8,165,121\) ([\d.]+) units, protects ([\d.]+)% of them; TBFH "
                       r"([\d.]+) units, protects ([\d.]+)% .*?poison flags \(US 9,444,676\) ([\d.]+) units.*?"
                       r"Suzuki ([\d.]+) units .*?this paper with rows ([\d.]+) units, without rows ([\d.]+) "
                       r"units; .*?repairs ([\d.]+)% need two segments with rows and ([\d.]+)% without")
        deg = re.findall(r"degree ([\d+-]+) \((\d+)\): ([\d.]+) / ([\d.]+) / ([\d.]+)", L[1])
        out[mode] = dict(g=g, deg=deg)
    c = {"geo": 2, "hop": 3}
    order = [("RFC 5286", 2), ("label per first hop", 3), ("IAC", 4), ("grouped sweep", 5), ("fixed runs", 6),
             ("TBFH", 8), ("poison flags", 10), (None, None), ("Suzuki", 11), ("without rows", 13), ("with rows", 12)]
    assert len(rows) == len(order), len(rows)
    for row, (name, idx) in zip(rows, order):
        if name is None:
            continue
        for mode in ("geo", "hop"):
            R.same(f"tab:allmethods {name} {mode}", row[c[mode]], *out[mode]["g"][idx])
    def two(cell):                                             # "... 88.0\% / 100\%"
        return re.search(r"([\d.]+)\\% / ([\d.]+)\\%", cell).groups()
    for row_i, idx, name in ((4, 7, "fixed runs protects"), (5, 9, "TBFH protects"),
                             (9, 15, "two segments without rows"), (10, 14, "two segments with rows")):
        a, b = two(rows[row_i][4])
        R.same(f"tab:allmethods {name} geo", a, *out["geo"]["g"][idx])
        R.same(f"tab:allmethods {name} hop", b, *out["hop"]["g"][idx])
    cap = sentence(R, whole, r"\(225 topologies, every router: ([\d{},]+)\s+routers, mean degree ([\d.]+);",
                   "tab:allmethods caption")
    if cap:
        R.same("tab:allmethods caption, routers", cap.group(1), out["geo"]["g"][0][0])
        R.same("tab:allmethods caption, degree", cap.group(2), *out["geo"]["g"][1])
    # the sentence that gives the cost by degree (Appendix H), geographic costs
    for name, count, a, b, cc in out["geo"]["deg"]:
        pat = r"([\d.]+)\s*/\s*([\d.]+)\s*/\s*([\d.]+)(?: SPF units)? at degree%s~?\s*%s\s+\(([\d{},]+)" % (
            "s" if "-" in name else "", name.replace("-", " to ").replace("+", r" and\s+more"))
        m = re.search(pat, tex)
        if not m:
            R.bad.append(f"cost by degree {name}: sentence not found in the paper")
            continue
        for g, v in zip(m.groups(), (a, b, cc, count)):
            R.same(f"cost by degree {name}", g, float(v), dec(v))
    return out


# -------------------------------------------------------------------------------- headline figures
def headline(tex, R, real, large, inc, tilfa, whatif, allm):
    def find(what, pattern):
        m = re.search(pattern, tex, re.S)
        if not m:
            R.bad.append(f"{what}: sentence not found in the paper")
        return m
    lo_hi = lambda xs: (min(xs), max(xs))
    gm = (real["geo"]["geo"][0], real["hop"]["geo"][0])
    for what, pat in (("abstract", r"output with ([\d.]+)--([\d.]+) times fewer arc scans, and (\d+)--(\d+) times fewer"),
                      ("claims table", r"([\d.]+)--([\d.]+)\$\\times\$ fewer arc scans on real topologies, (\d+)--(\d+)\$\\times\$")):
        m = find(what, pat)
        if m:
            R.same(what + ", fewer arc scans, low", m.group(1), min(gm))
            R.same(what + ", fewer arc scans, high", m.group(2), max(gm))
            R.same(what + ", large graphs, low", m.group(3), min(large))
            R.same(what + ", large graphs, high", m.group(4), max(large))
    ours = lo_hi(inc["geo"]["ours"]); rfc = lo_hi(inc["geo"]["rfc"]); scr = lo_hi(inc["geo"]["scratch"])
    ratio = inc["geo"]["labels"][1] / inc["geo"]["labels"][0]
    m = find("abstract, update", r"update costs\s+([\d.]+)--([\d.]+) SPF units, against ([\d.]+)--([\d.]+) for the "
                                 r"RFC procedure with incremental SPF and (\d+)--(\d+) for\s+recomputation, with "
                                 r"([\d.]+) times fewer labels; a first run (\d+) times longer")
    if m:
        for g, v in zip(m.groups()[:7], (*ours, *rfc, *scr, ratio)):
            R.same("abstract, update", g, v, 3)
        R.about("abstract, first run", m.group(8), whatif["geo"]["ratio"])
    m = find("claims table, update", r"([\d.]+)--([\d.]+) SPF units on average \(RFC trees kept incrementally:\s+"
                                     r"([\d.]+)--([\d.]+)\), ([\d.]+)\$\\times\$ less state")
    if m:
        for g, v in zip(m.groups(), (*ours, *rfc, ratio)):
            R.same("claims table, update", g, v, 3)
    m = find("abstract, TI-LFA", r"at about (\d+) SPF units")
    if m:
        R.about("abstract, TI-LFA geo", m.group(1), tilfa["geo"]["ours"])
        R.about("abstract, TI-LFA hop", m.group(1), tilfa["hop"]["ours"])
    m = find("abstract, patch", r"a failure is a patch of about (\d+) entries")
    if m:
        R.about("abstract, patch", m.group(1), whatif["geo"]["patch"])
    m = find("claims table, cap loses", r"the cap of 16 loses pairs on about (\d+)\\% of topologies")
    if m:
        R.about("claims table, cap loses, geo", m.group(1), 100 * real["geo"]["lost"])
    g = allm["geo"]["g"]; h = allm["hop"]["g"]
    m = find("Section 6, link protection without rows",
             r"([\d.]+) SPF units per router for ours against ([\d.]+) \(([\d.]+) against ([\d.]+) with\s+hop counts\)")
    if m:
        for x, v in zip(m.groups(), (g[13], g[11], h[13], h[11])):
            R.same("Section 6, link protection without rows", x, *v)
    m = find("Section 6, two segments", r"two segments are needed in ([\d.]+)\\% of the repairs without rows and in "
                                        r"([\d.]+)\\% with them")
    if m:
        R.same("Section 6, two segments without rows", m.group(1), *g[15])
        R.same("Section 6, two segments with rows", m.group(2), *g[14])
    m = find("Section 6, with rows", r"With the rows, link protection alone costs ([\d.]+) units \(([\d.]+)\)")
    if m:
        R.same("Section 6, with rows geo", m.group(1), *g[12])
        R.same("Section 6, with rows hop", m.group(2), *h[12])
    m = find("Section 8, local LFAs", r"\$k\+1=([\d.]+)\$ SPF units for RFC~5286, ([\d.]+) for the Dijkstra with a "
                                      r"label per first hop,\s+([\d.]+) for IAC and ([\d.]+) for the grouped sweep "
                                      r"\(([\d.]+) for IAC and ([\d.]+) for the sweep with hop counts\)")
    if m:
        for x, v in zip(m.groups(), (g[2], g[3], g[4], g[5], h[4], h[5])):
            R.same("Section 8, local LFAs", x, *v)
    m = find("Section 8, heuristics", r"heuristics cost ([\d.]+) and ([\d.]+) units and protect (\d+)\\% and (\d+)\\%")
    if m:
        for x, v in zip(m.groups(), (g[6], g[8], g[7], g[9])):
            R.same("Section 8, heuristics", x, *v)


def srlg(res, tex, R, tilfa):
    tot = 0
    for mode in ("geo", "hop"):
        L = lines_of(os.path.join(res, "tilfa_srlg_summary.txt"), mode)[0]
        g = grab(L, r"searches for all groups of a router: ([\d.]+) SPF units; evaluated as defined: one SPF per "
                    r"group, ([\d.]+) per router \| (\d+) repair paths, segments 0/1/2/3/4\+: ([\d.]+)% ([\d.]+)% "
                    r"([\d.]+)% ([\d.]+)% ([\d.]+)%.*?oracle: (\d+) paths")
        tot += g[8][0]
        if mode == "geo":
            for m in re.finditer(r"(?:of ([\d,]+) repair\s+paths |paired: )([\d.]+)\\% (?:of the repair paths )?need "
                                 r"no segment, ([\d.]+)\\% one, ([\d.]+)\\% two and\s+([\d.]+)\\% more", tex):
                if m.group(1):
                    R.same("shared-risk groups, repair paths", m.group(1), g[2][0])
                for x, v in zip(m.groups()[1:], (g[3][0], g[4][0], g[5][0], g[6][0] + g[7][0])):
                    R.same("shared-risk groups, segments", x, v, 2)
            for m in re.finditer(r"groups\s+of a router cost ([\d.]+) SPF\s+units,? against ([\d.]+) SPFs", tex):
                R.same("shared-risk groups, cost", m.group(1), *g[0])
                R.same("shared-risk groups, cost as defined", m.group(2), *g[1])
    for m in re.finditer(r"61,782 (?:repair paths on random networks )?and ([\d,]+)", tex):
        R.same("shared-risk groups, paths checked on real topologies", m.group(1), tot)
    for m in re.finditer(r"repair paths (?:and|of) ([\d,]+) routers (?:of|on the) real topologies", tex):
        R.same("TI-LFA, routers checked against the oracle", m.group(1), tilfa["geo"]["checked"])


def check(res, paper):
    tex = open(paper).read()
    R = Report()
    real = t_real(res, tex, R)
    large = t_large(res, tex, R)
    inc = t_inc(res, tex, R)
    tilfa = t_tilfa(res, tex, R)
    whatif = t_whatif(res, tex, R)
    t_batch(res, tex, R)
    t_local(res, tex, R)
    t_parallel(res, tex, R)
    allm = t_all(res, tex, R)
    headline(tex, R, real, large, inc, tilfa, whatif, allm)
    srlg(res, tex, R, tilfa)
    for b in R.bad:
        print("MISMATCH  " + b)
    print(f"{R.ok} measured numbers of the paper compared with the files in {res}: {len(R.bad)} differ "
          f"({R.skipped} wall-clock times in the same tables are not compared)")
    if not R.bad:
        print("all numbers of the paper equal the measurement files")
    return not R.bad


# ----------------------------------------------------------------------------------------- compare
EXACT = ["baselines_summary.txt", "batch_links_summary.txt", "batch_summary.txt", "incremental_summary.txt",
         "labels_summary.txt", "tilfa_inc_summary.txt", "tilfa_srlg_summary.txt", "tilfa_summary.txt",
         "uloop_summary.txt", "whatif_summary.txt", "parallel_model.csv", "tilfa_real.csv", "incremental_real.csv"]
TIMED = {"pipeline_real.csv": None, "pipeline_large.csv": None, "local_lfa.csv": None,
         "dense_gemm.csv": ("n", "p", "m", "W", "threads", "kind")}   # None: drop the columns named t_*


def compare(a, b):
    same, diff = 0, []
    for name in EXACT + sorted(TIMED):
        pa, pb = os.path.join(a, name), os.path.join(b, name)
        if not (os.path.exists(pa) and os.path.exists(pb)):
            diff.append(f"{name}: missing in {a if not os.path.exists(pa) else b}")
            continue
        if name in TIMED:
            keep = TIMED[name]
            load = lambda p: [[v for k, v in r.items() if (k in keep if keep else not k.startswith("t_"))]
                              for r in csv.DictReader(open(p))]
            xa, xb = load(pa), load(pb)
        else:
            xa, xb = open(pa).read().split("\n"), open(pb).read().split("\n")
        if xa == xb:
            same += 1
        else:
            first = next((i for i, (x, y) in enumerate(zip(xa, xb)) if x != y), min(len(xa), len(xb)))
            diff.append(f"{name}: first difference in line {first + 1}")
    for d in diff:
        print("DIFFERENT  " + d)
    print(f"{same} of {len(EXACT) + len(TIMED)} measurement files compared: {len(diff)} differ "
          f"(wall-clock columns of {', '.join(sorted(TIMED))} left out)")
    if not diff:
        print("all regenerated files equal the shipped ones")
    return not diff


if __name__ == "__main__":
    if len(sys.argv) != 4 or sys.argv[1] not in ("check", "compare"):
        print(__doc__)
        raise SystemExit(2)
    ok = check(sys.argv[2], sys.argv[3]) if sys.argv[1] == "check" else compare(sys.argv[2], sys.argv[3])
    raise SystemExit(0 if ok else 1)
