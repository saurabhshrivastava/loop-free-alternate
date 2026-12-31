"""The Python module printed in the Internet-Draft is the tested one.

Extracts the <sourcecode> block from the draft's XML, checks that its syntax tree equals that of
code/lfa_reference.py apart from documentation strings, runs both functions of the extracted module
on the draft's test vector and on random networks, and compares them with code/lfa_reference.py.

Usage: python3 -I code/check_draft_listing.py [path to the draft .xml]
"""
import ast, os, random, sys, types
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lfa_reference as L

DRAFT = os.path.join(HERE, "..", "ietf", "draft-shrivastava-rtgwg-lfa-slack-computation-00.xml")
LINKS = [(0, 1, 1), (0, 2, 1), (0, 4, 1), (1, 2, 1), (1, 3, 1), (1, 5, 2), (2, 6, 2), (4, 6, 2), (5, 6, 3)]
EXPECTED = {
    "lfa": {(1, 1): (1, 2), (1, 3): (1, 2), (1, 5): (1, 2), (2, 2): (1, 1), (2, 6): (2, 4), (4, 4): None,
            (4, 6): (2, 2)},
    "np_lfa": {(1, 1): None, (1, 3): None, (1, 5): None, (2, 2): None, (2, 6): (2, 4), (4, 4): None,
               (4, 6): (2, 2)},
    "pq_link": {1: {2, 3, 5, 6}, 2: {1, 3, 5, 6}, 4: {6}},
    "pq_node": {1: {2, 6}, 2: {1, 3, 5, 6}, 4: {6}},
    "remote_np": {(1, 3): None, (1, 5): (2, 6)},
}


def strip_docstrings(tree):
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.ClassDef)) and node.body:
            first = node.body[0]
            if isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant) \
                    and isinstance(first.value.value, str):
                node.body = node.body[1:] or [ast.Pass()]
    return ast.dump(tree)


def main(path):
    xml = open(path).read()
    a = xml.index("<![CDATA[", xml.index("<sourcecode")) + len("<![CDATA[")
    code = xml[a:xml.index("]]></sourcecode>", a)]
    assert max(map(len, code.split("\n"))) <= 69, "a code line is too long for the text format"
    same = strip_docstrings(ast.parse(code)) == strip_docstrings(ast.parse(open(L.__file__).read()))
    assert same, "the listing in the draft differs from code/lfa_reference.py"
    M = types.ModuleType("draft_listing")
    exec(compile(code, "draft_listing", "exec"), M.__dict__)
    adj = [dict() for _ in range(7)]
    for u, v, w in LINKS:
        adj[u][v] = adj[v][u] = w
    for f in (M.rfc_reference, M.slack_pipeline, L.rfc_reference, L.slack_pipeline):
        assert f(adj, 0)[0] == EXPECTED, ("test vector", f.__name__)
    assert M.rfc_reference(adj, 0)[1]["scans"] == 108 and M.slack_pipeline(adj, 0)[1]["scans"] == 56
    rng, routers = random.Random(7), 0
    for _ in range(300):
        n = rng.randint(3, 14)
        g = L.random_graph(n, rng.randint(0, min(n, (n - 1) * (n - 2) // 2)), rng.choice([1, 2, 5]), rng)
        for S in range(n):
            assert M.slack_pipeline(g, S)[0] == M.rfc_reference(g, S)[0] == L.slack_pipeline(g, S)[0]
            routers += 1
    print(f"draft listing OK: same syntax tree as code/lfa_reference.py, test vector reproduced, "
          f"{routers} routers on 300 random networks agree")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else DRAFT)
