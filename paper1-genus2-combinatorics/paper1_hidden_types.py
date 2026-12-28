#!/usr/bin/env python3
"""
Checks for Section 8.5, "Which types are reached by expansion alone?", of version 2 of
arXiv:2611.18684.  Uses paper1_verification.py, in the same directory.  Run:

    python3 paper1_hidden_types.py

Everything is on the dual side: T is a map on the sphere with six vertices, all faces
of degree >= 3 and no vertex of degree one.
"""
import itertools, sys
from collections import Counter
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else ".")
import networkx as nx
from paper1_verification import (all_maps, canon, contractions, dual_multigraph, expansions,
                                 faces, from_code, leaf_free, realizable, vertices)

def close(start, f):
    out, new = set(start), set(start)
    while new:
        new = set().union(*(f(c) for c in new)) - out
        out |= new
    return out

def edges(c):
    s = from_code(c); at = {d: i for i, v in enumerate(vertices(s)) for d in v}
    return [(at[2 * k], at[2 * k + 1]) for k in range(len(s) // 2)]

def hamiltonian(c):
    E = {frozenset(e) for e in edges(c)}
    return any(all(frozenset((p[i], p[(i + 1) % 6])) in E for i in range(6))
               for p in ((0,) + q for q in itertools.permutations(range(1, 6))))

def two_trees(c):
    g = dual_multigraph(c); V = set(g)
    tree = lambda h: nx.is_connected(h) and h.number_of_edges() == h.number_of_nodes() - 1
    return any(tree(g.subgraph(A)) and tree(g.subgraph(V - set(A)))
               for r in range(1, len(V) // 2 + 1) for A in itertools.combinations(V, r))

def no_contraction_criterion(c):
    E = edges(c); deg = Counter(v for e in E for v in e); mult = Counter(frozenset(e) for e in E)
    br = {frozenset(e) for e in nx.bridges(nx.Graph(E))}
    return all((frozenset((a, b)) in br and mult[frozenset((a, b))] == 1)
               or (a == b and deg[a] == 3) or (a != b and min(deg[a], deg[b]) == 2) for a, b in E)

def check(name, got, want):
    print(("ok   " if got == want else "FAIL ") + name + ":", got); assert got == want

if __name__ == "__main__":
    allT = {c for c in all_maps() if leaf_free(from_code(c))}
    gen = [c for c in allT if len(c) == 24]
    degs = lambda c: sorted(len(v) for v in vertices(from_code(c)))
    octa = next(c for c in gen if degs(c) == [4] * 6); stk = next(c for c in gen if degs(c) == [3, 3, 4, 4, 5, 5])
    H = close({octa, stk}, contractions); hexagon = next(c for c in allT if len(c) == 12)
    R = close({hexagon}, expansions); real = {c for c in allT if realizable(c)}
    check("types; hierarchy; reached by expansion", (len(allT), len(H), len(R)), (280, 90, 128))
    check("reached = Hamiltonian = two trees", all((c in R) == hamiltonian(c) == two_trees(c) for c in allT), True)
    check("reached types contracting to Theta_6, of the 90", sum(hexagon in close({c}, contractions) for c in H), 66)
    ends = [c for c in H if not contractions(c)]
    check("types of the 90 without admissible contraction (face degrees of T)",
          sorted(sorted(len(f) for f in faces(from_code(c))) for c in ends),
          [[3, 3, 8], [3, 4, 7], [4, 4, 4, 4], [4, 5, 5], [6, 6]])
    check("both generic types contract to all five", all(set(ends) <= close({c}, contractions) for c in (octa, stk)), True)
    check("terminal criterion on all 280", all(no_contraction_criterion(c) == (not contractions(c)) for c in allT), True)
    EC = close(R, contractions)
    check("expand, then contract: total; of the 90; generic", (len(EC), len(EC & H), len(EC & set(gen))), (210, 90, 11))
    check("expand, contract, expand", len(close(EC, expansions)), 280)
    check("realizable: reached, not reached; generic", (len(real & R), len(real - R), len(real & R & set(gen)), len((real - R) & set(gen))), (64, 52, 7, 3))
    check("per level of the hierarchy, not reached", [sum(1 for c in H - R if len(c) == 2 * e) for e in range(12, 5, -1)], [0, 0, 2, 9, 10, 3, 0])
