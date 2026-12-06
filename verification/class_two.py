"""Check the high-resistance host formulas on fixed cubic skeletons (no SAT)."""

from itertools import combinations, product
import json

P = {3, 4, 5, 6}
N = {1, 2, 7, 8}
PART = ({0, 1, 8}, {2, 7}, {3, 6}, {4, 5})
KEPT = {0, 2, 3, 4}
TARGET = {(2, 5), (3, 7), (4, 6)}
ORDINARY = {
    (0, 2): 2,
    (0, 7): 7,
    (1, 6): 7,
    (1, 7): 2,
    (2, 6): 1,
    (2, 8): 7,
    (3, 4): 7,
    (3, 5): 1,
    (3, 8): 2,
    (4, 7): 1,
    (5, 6): 8,
}
MARK = {6: 3, 2: 4, 7: 5, 3: 6}


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def two_shades(n, skeleton):
    # Hierholzer from the auxiliary vertex, allowing odd length of the circuit.
    adj = [[] for _ in range(n + 1)]
    for u, v in list(skeleton) + [(v, n) for v in range(n)]:
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(a) == 4 for a in adj[:n]) and n % 2 == 0
    used = set()
    walk = [n]
    tour = []
    while walk:
        u = walk[-1]
        while adj[u] and edge(u, adj[u][-1]) in used:
            adj[u].pop()
        if not adj[u]:
            tour.append(walk.pop())
            continue
        v = adj[u].pop()
        used.add(edge(u, v))
        walk.append(v)
    assert tour[0] == tour[-1] == n and len(used) + 1 == len(tour)
    return {
        edge(u, v): (1, 8)[i % 2]
        for i, (u, v) in enumerate(zip(tour, tour[1:]))
        if n not in (u, v)
    }


def verify(n, skeleton):
    skeleton = set(skeleton)
    link = two_shades(n, skeleton)
    g = {}
    ports = {}
    for b in range(n):
        rows = sorted(
            (v if u == b else u, c) for (u, v), c in link.items() if b in (u, v)
        )
        g[b] = min(set(range(4)) - {g[w] for w, _ in rows if w in g})
        reds = [w for w, c in rows if c == 1]
        blues = [w for w, c in rows if c == 8]
        for w in reds + blues:
            ports[b, w] = 0
        ports[b, reds[0]] = 1
        ports[b, blues[0]] = 8
        assert len({ports[b, w] for w, _ in rows}) == 3
    tags = {}
    points = {}
    phi = {}
    total = {}
    factor = set()
    shore = {}

    def put(u, v, c, final, in_factor=False):
        e = edge(u, v)
        assert e not in phi
        phi[e] = c
        total[e] = final
        if in_factor:
            factor.add(e)

    next_site = 9 * n
    for b in range(n):
        pallet = [g[b]] + sorted(set(range(4)) - {g[b]})
        ordinary_map = dict(zip((1, 7, 8, 2), [sorted(N)[i] for i in pallet]))
        for i, part in enumerate(PART):
            for v in part:
                tags[9 * b + v] = pallet[i]
                shore[9 * b + v] = b
                points[9 * b + v] = MARK.get(v, ordinary_map[(1, 7, 8, 2)[i]])
        for u, v in combinations(range(9), 2):
            if any({u, v} <= part for part in PART):
                continue
            c = (u + v) % 9
            assert c and c <= 8
            hit = (u, v) in TARGET
            final = c if c in P else (9 if hit else ordinary_map[ORDINARY[u, v]])
            if {u, v} <= KEPT:
                put(9 * b + u, 9 * b + v, c, final, hit)
                continue
            omit = min(N - {c})
            shades = [c] + sorted((P | N) - {omit, c})
            internal = min(N - {omit, c})
            left = min(set(range(4)) - {tags[9 * b + u]})
            right = min(set(range(4)) - {left, tags[9 * b + v]})
            base = next_site
            next_site += 14
            lpoint = min(N - {final, points[9 * b + u]})
            rpoint = min(N - {final, lpoint, points[9 * b + v]})
            transfer = {p: p for p in P}
            transfer[c if hit else internal] = 9
            if c in N:
                transfer[c] = final
            others = sorted(set(shades) - transfer.keys())
            available = sorted((N | {9}) - {lpoint, rpoint} - set(transfer.values()))
            assert len(others) == len(available)
            transfer.update(zip(others, available))
            for i in range(14):
                tags[base + i] = left if i < 7 else right
                shore[base + i] = b
                points[base + i] = lpoint if i < 7 else rpoint
            for i, j in product(range(7), repeat=2):
                if i == j == 0:
                    continue
                color = shades[(i + j) % 7]
                put(
                    base + i,
                    base + 7 + j,
                    color,
                    transfer[color],
                    color == (c if hit else internal),
                )
            put(9 * b + u, base, c, final, hit)
            put(9 * b + v, base + 7, c, final, hit)
    for (u, v), c in link.items():
        put(9 * u + ports[u, v], 9 * v + ports[v, u], c, 9, True)
    seen = {v: set() for v in tags}
    for (u, v), c in phi.items():
        assert tags[u] != tags[v] and c not in seen[u] | seen[v]
        seen[u].add(c)
        seen[v].add(c)
    missing = {v: (P | N) - row for v, row in seen.items()}
    assert all(len(row) == 1 for row in missing.values())
    assert all(not (missing[u] & missing[v] & P) for u, v in phi)
    occupied = {v: {p} for v, p in points.items()}
    for e, d in total.items():
        u, v = e
        assert (e in factor) == (d == 9) and (d not in P or d == phi[e])
        assert (
            points[u] != points[v]
            and 1 <= d <= 9
            and d not in occupied[u] | occupied[v]
        )
        occupied[u].add(d)
        occupied[v].add(d)
    fends = [v for e in factor for v in e]
    assert all(phi[e] in N for e in factor) and len(set(fends)) == len(fends) == len(
        tags
    )
    for b in range(n):
        old = [9 * b + v for v in KEPT]
        assert all(edge(u, v) in phi for u, v in combinations(old, 2))
        cells = {v for v, s in shore.items() if s == b}
        inside = sum(u in cells and v in cells for u, v in phi)
        cut = sum((u in cells) != (v in cells) for u, v in phi)
        assert (len(cells), inside, cut) == (345, 1206, 3)
        assert inside - 7 * (len(cells) // 2) == 2
    return dict(
        skeleton_vertices=n,
        host_vertices=len(tags),
        edges=len(phi),
        perfect_free_matching=len(factor),
        resistance_lower_bound=2 * n,
        proper_four_vertices_and_marked_eight_edges=True,
        full_total_nine_checked=True,
    )


if __name__ == "__main__":
    k4 = set(combinations(range(4), 2))
    petersen = (
        {edge(i, (i + 1) % 5) for i in range(5)}
        | {(i, i + 5) for i in range(5)}
        | {edge(i + 5, (i + 2) % 5 + 5) for i in range(5)}
    )
    # Two copies of K4 with one edge subdivided, joined at the new vertices.
    bridged = {edge(5 * k + u, 5 * k + v) for k in (0, 1) for u, v in k4 - {(0, 1)}}
    bridged.update({(0, 4), (1, 4), (5, 9), (6, 9), (4, 9)})
    print(
        json.dumps(
            [verify(n, e) for n, e in ((4, k4), (10, petersen), (10, bridged))],
            indent=2,
        )
    )
