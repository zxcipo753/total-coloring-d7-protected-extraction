"""Incidence checks for the simultaneous repairs and the grouped matching lemma."""

from functools import lru_cache
from itertools import combinations, permutations, product
import json
from hosts import build, edge


def index_edges(vertices, edges):
    incident = {u: [] for u in vertices}
    for u, v in edges:
        assert u != v
        incident[u].append(v)
        incident[v].append(u)
    return incident


def check_colors(vertices, colors, tags):
    seen = {u: ({tags[u]} if u in tags else set()) for u in vertices}
    for (u, v), c in colors.items():
        assert 0 <= c < 5 and c not in seen[u] | seen[v]
        seen[u].add(c)
        seen[v].add(c)


def repair_shores(t):
    vertices, phi, _, _ = build(t)
    coords = {(b, v) for s, i, b, v in vertices if s == i == 0}
    colors = {
        edge(u[2:], v[2:]): c - 4
        for (u, v), c in phi.items()
        if c >= 4 and u[:2] == v[:2] == (0, 0)
    }
    adj = index_edges(coords, colors)
    prescribed = set()
    for b in range(2 * t):
        j, parallel = divmod(b, 2)
        local = (
            ((1, 8), (0, 6), (3, 5), (4, 7))
            if parallel
            else ((0, 6), (1, 7), (2, 4), (3, 5))
        )
        prescribed.update(edge((b, u), (b, v)) for u, v in local)
        if not parallel:
            prescribed.add(edge((b, 8), ((j + 1) % t, 9)))
    assert prescribed <= colors.keys()
    endpoints = [u for e in prescribed for u in e]
    assert len(endpoints) == len(set(endpoints))
    defects = coords - set(endpoints)
    assert defects == {(b, 2) for b in range(1, 2 * t, 2)}
    remotes = set()
    for b, v in defects:
        w = (b, 8)
        assert w not in remotes and w in adj[b, v] and len(adj[w]) == 4
        remotes.add(w)
        assert set(adj[b, v]) - {w} == {(b, 4), (b, 5)}
        for labels in permutations(range(4)):
            assert labels[4 // 2] == labels[5 // 2] != labels[v // 2]
    return coords, colors, len(defects)


def check_stretched(t):
    coords, old, defects = repair_shores(t)
    vertices = set(range(len(coords)))
    base = {u: i for i, u in enumerate(sorted(coords))}
    # Vary the permutations between shores. Counts per original shore stay even.
    tags = {base[b, v]: (v // 2 + b) % 4 for b, v in coords if v < 8}
    seen = {i: set() for i in vertices}
    old4 = {}
    color5 = {}
    for (u, v), c in old.items():
        a, b = base[u], base[v]
        start = len(vertices)
        vertices.update(range(start, start + 8))
        for z in (a, b):
            assert c not in seen[z]
            seen[z].add(c)
        x = 4 if tags.get(a) == c else c
        y = 4 if tags.get(b) == c else c
        four = [x] + [z for z in range(5) if z not in {x, y}][:3]
        assert len(set(four)) == 4
        for i, j in product(range(4), repeat=2):
            if i == j == 0:
                continue
            e = edge(start + i, start + 4 + j)
            old4[e] = c ^ i ^ j
            color5[e] = four[i ^ j]
        for z, p, h in ((a, start, x), (b, start + 4, y)):
            e = edge(z, p)
            old4[e] = c
            color5[e] = h
    check_colors(vertices, old4, {})
    check_colors(vertices, color5, tags)
    adj = index_edges(vertices, old4)
    assert all(len(row) + (v in tags) == 4 for v, row in adj.items())
    for u in tags:
        assert not tags.keys() & (
            set(adj[u]) | {w for v in adj[u] for w in adj[v] if w != u}
        )
    return dict(
        t=t,
        original_shores=2 * t,
        assigned_defects=defects,
        stretched_vertices=len(vertices),
        stretched_edges=len(old4),
        all_incidences_checked=True,
    )


def wheels(count):
    # Four-wheel copies joined by a 2-edge sum on alternating opposite rim edges.
    es = {}
    for k in range(count):
        for i in range(4):
            es[edge(5 * k + i, 5 * k + 4)] = i
            es[edge(5 * k + i, 5 * k + (i + 1) % 4)] = (i + 2) % 4
    for k in range(count - 1):
        u = 5 * k + 2 * (k % 2)
        v = u + 1
        c = es.pop(edge(u, v))
        assert es.pop(edge(u + 5, v + 5)) == c
        es[edge(u, u + 5)] = es[edge(v, v + 5)] = c
    vs = set(range(5 * count))
    check_colors(vs, es, {})
    for e in es:
        adj = index_edges(vs, es.keys() - {e})
        reached = {0}
        stack = [0]
        while stack:
            for u in adj[stack.pop()]:
                if u not in reached:
                    reached.add(u)
                    stack.append(u)
        assert reached == vs
    return vs, es


def pairs(rest):
    if not rest:
        yield ()
        return
    u, *other = rest
    for p in pairs(other):
        yield ((u,),) + p
    for i, v in enumerate(other):
        for p in pairs(other[:i] + other[i + 1 :]):
            yield ((u, v),) + p


def matching_cover(n, edges, required):
    neighbors = index_edges(range(n), edges)

    @lru_cache(None)
    def possible(mask):
        remaining = [v for v in required if mask >> v & 1]
        if not remaining:
            return True
        u = min(remaining, key=lambda x: sum(mask >> v & 1 for v in neighbors[x]))
        return any(
            possible(mask ^ (1 << u) ^ (1 << v)) for v in neighbors[u] if mask >> v & 1
        )

    return possible((1 << n) - 1)


def group_checks():
    total = exceptions = 0
    for k in (1, 2, 3):
        vs, es = wheels(k)
        adj = index_edges(vs, es)
        quartics = sorted(v for v in vs if len(adj[v]) == 4)
        for omit in [None] + quartics:
            for groups in pairs([w for w in quartics if w != omit]):
                expanded = set(es)
                incident = False
                for i, group in enumerate(groups, start=len(vs)):
                    for w in group:
                        for z in adj[w]:
                            if len(adj[z]) == 3:
                                expanded.add(edge(i, z))
                                incident = True
                ok = matching_cover(len(vs) + len(groups), expanded, vs)
                predicted = len(vs) % 2 == 0 or incident
                assert ok == predicted
                total += 1
                exceptions += not ok
    return dict(test_partitions=total, necessary_empty_cut_exceptions=exceptions)


def frozen_tree():
    # Enumerate only the four local center-edge choices, not graphs.
    groups = {i: set(range(3)) - {i} for i in range(3)}
    minimum = 10
    for center in permutations(range(5), 4):
        if any(center[i] == i for i in range(3)):
            continue
        cost = int(center[3] != 3)
        for i in range(3):
            avail = set(range(5)) - {i, center[i]}
            a, b = sorted(groups[i])
            cost += min(int(x != a) + int(y != b) for x, y in permutations(avail, 2))
        minimum = min(minimum, cost)
    assert minimum == 2
    return minimum


def six_and_seven():
    vs, colors, missed = repair_shores(2)
    incident = index_edges(vs, colors)
    check_colors(vs, colors, {})
    assert (
        len(vs) == 38
        and missed == 2
        and sum(len(z) == 4 for z in incident.values()) == 6
    )
    for e in colors:
        neighbor = index_edges(vs, colors.keys() - {e})
        stack = [min(vs)]
        reach = set(stack)
        while stack:
            for z in neighbor[stack.pop()]:
                if z not in reach:
                    reach.add(z)
                    stack.append(z)
        assert reach == vs
    tags = {u: u[1] // 2 for u in vs if u[1] < 8}
    assert all(tags[u] != tags[v] for u, v in colors if u in tags and v in tags)
    # The four disjoint odd sets produce the certificate independently for each shade.
    hubs = {v for v in vs if v[1] == 9}
    assert len(hubs) == 2
    for a in range(5):
        remaining = {v for v in vs if tags.get(v) != a}
        for b in range(4):
            inside = {v for v in remaining if v[0] == b and v[1] != 9}
            assert len(inside) % 2 and all(
                n in hubs or n in inside
                for v in inside
                for n in incident[v]
                if n in remaining
            )
    vs7, es7 = wheels(7)
    adj = index_edges(vs7, es7)
    assert (
        all(len(adj[v]) in (3, 4) for v in vs7)
        and sum(len(z) == 4 for z in adj.values()) == 7
    )
    eligible = next(
        v
        for v in sorted(vs7)
        if len(adj[v]) == 3 and any(len(adj[w]) == 4 for w in adj[v])
    )
    assert len(vs7) % 2 and matching_cover(len(vs7), es7, vs7 - {eligible})
    return dict(
        bridgeless_six_quartics_vertices=38,
        five_certified_deficiencies_at_least=2,
        bridgeless_seven_quartics_vertices=len(vs7),
        eligible_single_miss=eligible,
    )


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                original_good_edges_necessarily_changed=frozen_tree(),
                grouped_four_wheels=group_checks(),
                six_and_seven_quartics=six_and_seven(),
                shore_repairs_and_spaced_labels=[check_stretched(t) for t in (4, 6)],
            ),
            indent=2,
        )
    )
