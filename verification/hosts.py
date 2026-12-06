"""Check the formulas for the regular host, its missing colors and its Kempe components."""

from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path

P = set(range(4))
N = set(range(4, 8))
MULT_OMEGA = (0, 2, 3, 1)  # multiplication by X modulo X^2+X+1


def edge(u, v):
    return tuple(sorted((u, v)))


def components(vertices, edges):
    adj = {v: [] for v in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    left = set(vertices)
    while left:
        root = left.pop()
        stack, part = [root], {root}
        while stack:
            for w in adj[stack.pop()]:
                if w in left:
                    left.remove(w)
                    part.add(w)
                    stack.append(w)
        yield part


def build(t):
    # With t=2 the two hubs have four distinct shore indices between them.
    assert t >= 2 and t % 2 == 0
    seed = json.loads(Path("matching_limit.json").read_text())
    local = [
        (tuple(e), c)
        for e, c in zip(seed["edges"], seed["edges8"])
        if max(e) < 9 and tuple(e) != (0, 8)
    ]
    layers = list(product(range(2), range(4)))
    ground = {}
    for j in range(t):
        ground[j, 9] = 3  # connector indexed by j
    for b in range(2 * t):
        for v in range(9):
            ground[b, v] = v // 2 if v < 8 else 2
    vertices = {(s, i, b, v) for s, i in layers for b, v in ground}
    colors, old7 = {}, {}

    def put(u, v, a, b):
        e = edge(u, v)
        assert u != v and e not in colors and u in vertices and v in vertices
        colors[e], old7[e] = a, b

    for s, i in layers:
        for b in range(2 * t):
            j, parallel = divmod(b, 2)
            # The two parallel edges of an even cycle receive different colors.
            entry = 4 + 2 * (j % 2) + parallel
            shift8 = entry ^ 6  # deleted old edge (0,8) had color 6
            shift7 = entry ^ 4  # 0's rainbow mate originally misses 4

            def pt(v):
                return s, i, b, v

            for (u, v), c in local:
                if v == 8:
                    new7 = ((4 + u) ^ MULT_OMEGA[u]) ^ shift7
                else:
                    value = u ^ v
                    rainbow = u < 4 and v == 4 + MULT_OMEGA[u]
                    new7 = 1 if rainbow else (value ^ shift7 if value >= 4 else value)
                put(pt(u), pt(v), c ^ shift8 if c >= 4 else c, new7)
            put(pt(0), (s, i, j, 9), entry, entry)
            put(pt(8), (s, i, (j + 1) % t, 9), entry, entry)
    for b, v in ground:
        if v in (8, 9):
            mark_shift = int(v == 8)
            for i, j in product(range(4), repeat=2):
                if i != j:
                    latin = MULT_OMEGA[i] ^ (j ^ MULT_OMEGA[j])
                    put((0, i, b, v), (1, j, b, v), latin ^ mark_shift, i ^ j)
        elif 4 <= v < 8:
            k = MULT_OMEGA.index(v - 4)
            j, parallel = divmod(b, 2)
            shift7 = (4 + 2 * (j % 2) + parallel) ^ 4
            missing = ((4 + k) ^ MULT_OMEGA[k]) ^ shift7
            for i in range(4):
                put((0, i, b, v), (1, i, b, v), 1, missing)
    vertex4 = {v: ground[v[2], v[3]] ^ v[0] for v in vertices}
    return vertices, colors, old7, vertex4


def audit_host(t):
    vertices, phi, psi, f = build(t)
    assert len(vertices) == 152 * t
    old = {v: set() for v in vertices}
    fresh = {v: set() for v in vertices}
    for (u, v), c in phi.items():
        assert f[u] != f[v] and c not in old[u] | old[v]
        d = psi[u, v]
        assert d not in fresh[u] | fresh[v]
        for w in (u, v):
            old[w].add(c)
            fresh[w].add(d)
    assert all(row == set(range(1, 8)) for row in fresh.values())
    assert len(next(components(vertices, phi))) == len(vertices)
    missed = {v: (P | N) - row for v, row in old.items()}
    assert all(len(row) == 1 for row in missed.values())
    mu = {v: next(iter(row)) for v, row in missed.items()}
    assert all((mu[v] in P) == (v[3] >= 8) for v in vertices)
    assert all(mu[u] != mu[v] or mu[u] not in P for u, v in phi)
    for s, i in product(range(2), range(4)):
        obstructed = {c: set() for c in N}
        for b in range(2 * t):
            u, v = (s, i, b, 0), (s, i, b, 2)
            assert mu[u] == mu[v] and edge(u, v) in phi
            obstructed[mu[u]].add(b)
        assert all(len(bs) == t // 2 for bs in obstructed.values())
    residual = [e for e, c in phi.items() if c in N]
    # Transport the certified nine-point coloring across each deleted core edge.
    # Ordinary shades 4..7 are permuted, and the free shade 8 is fixed.
    seed = json.loads(Path("matching_limit.json").read_text())
    template = {tuple(e): c for e, c in zip(seed["edges"], seed["total_edges"])}
    frozen_points = {}
    for v in vertices:
        side, _, b, site = v
        if site >= 8:
            frozen_points[v] = mu[v]
        else:
            j, parallel = divmod(b, 2)
            entry = 4 + 2 * (j % 2) + parallel
            frozen_points[v] = seed["total_points"][site] ^ (entry ^ 7) ^ side
    frozen_inc = {v: {c} for v, c in frozen_points.items()}
    for (u, v), c in phi.items():
        if c in N:
            if u[3] == 9 or v[3] == 9:
                c = c ^ u[0]
            else:
                assert u[:3] == v[:3]
                j, parallel = divmod(u[2], 2)
                entry = 4 + 2 * (j % 2) + parallel
                c = template[edge(u[3], v[3])]
                if c != 8:
                    c = c ^ (entry ^ 7) ^ u[0]
        assert (
            c not in frozen_inc[u] | frozen_inc[v]
            and frozen_points[u] != frozen_points[v]
        )
        frozen_inc[u].add(c)
        frozen_inc[v].add(c)
    assert len(list(components(vertices, residual))) == 8
    # Each remaining nine-site shore is connected with exactly two external edges.
    for b in range(2 * t):
        block = {(0, 0, b, v) for v in range(9)}
        assert (
            len(next(components(block, [e for e in residual if set(e) <= block]))) == 9
        )
        cut = [e for e in phi if phi[e] in N and len(block.intersection(e)) == 1]
        assert len(cut) == 2 and all(any(v[3] == 9 for v in e) for e in cut)
        for u, v in combinations(range(8), 2):
            assert (edge((0, 0, b, u), (0, 0, b, v)) in phi) == (u // 2 != v // 2)
    # This checks every two-color path and cycle of the displayed coloring,
    # using incidences alone. It does not search other graphs or colorings.
    nontrivial = 0
    for p, h in product(sorted(P), sorted(N)):
        es = [e for e, c in phi.items() if c in (p, h)]
        for part in components(vertices, es):
            if len(part) < 2:
                continue
            touched = {b for _, _, b, v in part if v != 9}
            assert len(touched) <= 1
            nontrivial += 1
    # Five perfect classes of the alternate seven-coloring certify the host gate.
    assert all(
        len({v for e, k in psi.items() if k == c for v in e}) == len(vertices)
        for c in range(1, 6)
    )
    # The remaining two classes are even cycles. Every edge has >=2 allowed
    # ordinary labels. An even cycle is 2-edge-choosable; construct its witness.
    inner = (4, 5, 6, 7)
    tags = {v: 4 + f[v] for v in vertices}
    total = {e: c - 1 if c <= 4 else 8 for e, c in psi.items() if c <= 5}
    tail = [e for e, c in psi.items() if c in (6, 7)]
    neighbors = defaultdict(list)
    for u, v in tail:
        neighbors[u].append(v)
        neighbors[v].append(u)
    for vs in components(vertices, tail):
        start = min(vs)
        prev, cur = None, start
        cycle = []
        while True:
            nxt = next(v for v in neighbors[cur] if v != prev)
            cycle.append(edge(cur, nxt))
            prev, cur = cur, nxt
            if cur == start:
                break
        assert len(cycle) % 2 == 0
        allowed = [set(inner) - {tags[u], tags[v]} for u, v in cycle]
        for first in sorted(allowed[0]):
            path = [{first: None}]
            for row in allowed[1:]:
                path.append(
                    {
                        k: next(v for v in path[-1] if v != k)
                        for k in row
                        if path[-1].keys() - {k}
                    }
                )
            ends = path[-1].keys() - {first}
            if ends:
                shade = min(ends)
                for ix in reversed(range(len(cycle))):
                    total[cycle[ix]] = shade
                    shade = path[ix][shade]
                break
        else:
            raise AssertionError("cycle extension")
    incidence = {v: {tags[v]} for v in vertices}
    assert total.keys() == phi.keys()
    for (u, v), c in total.items():
        assert c not in incidence[u] | incidence[v] and tags[u] != tags[v]
        incidence[u].add(c)
        incidence[v].add(c)
    return dict(
        t=t,
        vertices=len(vertices),
        edges=len(phi),
        residual_components=8,
        shores_per_component=2 * t,
        deficiency_lower_bound=t,
        possible_markable_protected_palettes=1,
        obstructing_shores_per_neutral_per_layer=t // 2,
        two_color_components_checked=nontrivial,
        frozen_split_total9_checked=True,
        alternate_split_total9_checked=True,
    )


def order_thirteen():
    data = json.loads(Path("matching_limit.json").read_text())
    f = data["vertices4"][:8] + [-1]
    es = {tuple(e) for e in data["residual_core"]}
    rows = [
        (0, 2, [(3, 8), (4, 7), (5, 6)]),
        (1, 0, [(1, 8), (4, 7), (5, 6)]),
        (2, 2, [(0, 6), (1, 7), (3, 8)]),
        (3, 0, [(1, 8), (2, 4), (3, 5)]),
        (4, 0, [(1, 6), (2, 5), (3, 8), (4, 7)]),
    ]
    for c, t, m in rows:
        ends = [u for e in m for u in e]
        assert set(m) <= es and len(ends) == len(set(ends))
        assert set(ends) == {v for v in range(9) if f[v] != c} - {t}
        assert f[t] not in (-1, c) and sum(t in e for e in es) == 3
        assert any(t in e and f[sum(e) - t] in (-1, c) for e in es)
    return len(rows)


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                original_single_defect_witnesses=order_thirteen(),
                regular_families=[audit_host(t) for t in (4, 6)],
            ),
            indent=2,
        )
    )
