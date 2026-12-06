"""Local construction of two maximal classes in a regular full edge-coloring."""

import json
from itertools import combinations, permutations
from hosts import edge


def missing(vertices, phi, palette):
    seen = {v: set() for v in vertices}
    for (u, v), c in phi.items():
        assert c in palette and c not in seen[u] | seen[v]
        seen[u].add(c)
        seen[v].add(c)
    assert all(len(palette - row) == 1 for row in seen.values())
    return {v: next(iter(palette - row)) for v, row in seen.items()}


def protect_two(vertices, initial, palette, first, second, neutral):
    """Only the input edge colors and three distinct designated shades are used."""
    assert len({first, second, neutral}) == 3 and {first, second, neutral} <= palette
    phi = dict(initial)
    mu = missing(vertices, phi, palette)
    steps = [0, 0, 0, 0]
    for u, v in phi:
        if mu[u] == mu[v] == first:
            old = phi[u, v]
            phi[u, v] = first
            mu[u] = mu[v] = old
            steps[0] += 1
    pinned = {e for e, c in phi.items() if c == first}

    def flip(path):
        for e in path:
            phi[e] = neutral if phi[e] == second else second

    while True:
        mu = missing(vertices, phi, palette)
        adj = {v: [] for v in vertices}
        for e, c in phi.items():
            if c in {second, neutral}:
                u, v = e
                adj[u].append((v, e))
                adj[v].append((u, e))
        pair_info = {}
        paths = []
        odd = None
        for root in sorted(v for v in vertices if mu[v] == second):
            path = []
            last = None
            v = root
            while True:
                exits = [(w, e) for w, e in adj[v] if w != last]
                if not exits:
                    break
                assert len(exits) == 1
                w, e = exits[0]
                path.append(e)
                last, v = v, w
            if mu[v] == second:
                odd = path
                break
            assert mu[v] == neutral
            idx = len(paths)
            paths.append((root, v, path))
            pair_info[root] = pair_info[v] = idx
        if odd is not None:
            flip(odd)
            steps[1] += 1
            continue
        cross = [
            e
            for e in phi
            if e[0] in pair_info
            and e[1] in pair_info
            and pair_info[e[0]] != pair_info[e[1]]
        ]
        improving = next((e for e in cross if phi[e] != first), None)
        if improving is not None:
            for u in improving:
                root, y, path = paths[pair_info[u]]
                if u == y:
                    flip(path)
            phi[improving] = second
            steps[2] += 1
            continue
        adj = {v: [] for v in pair_info}
        for u, v in cross + [(u, v) for u, v, _ in paths]:
            adj[u].append(v)
            adj[v].append(u)
        parity = {}
        for v in adj:
            if v in parity:
                continue
            parity[v] = 0
            stack = [v]
            while stack:
                x = stack.pop()
                for y in adj[x]:
                    if y not in parity:
                        parity[y] = 1 - parity[x]
                        stack.append(y)
                    else:
                        assert parity[y] != parity[x]
        for u, y, path in paths:
            if parity[y] == 0:
                flip(path)
                steps[3] += 1
        break
    final = missing(vertices, phi, palette)
    assert pinned == {e for e, c in phi.items() if c == first}
    assert all(final[u] != final[v] or final[u] not in {first, second} for u, v in phi)
    return phi, steps


if __name__ == "__main__":
    # Pair two odd 9-site shores on the three original degree-six sites.
    parts = ({0, 1, 8}, {2, 7}, {3, 6}, {4, 5})
    colors = {}
    for b in (0, 9):
        for u, v in combinations(range(9), 2):
            if not any({u, v} <= part for part in parts):
                colors[b + u, b + v] = (u + v) % 9
    for v, c in ((0, 1), (1, 2), (8, 7)):
        colors[v, v + 9] = c
    counts = [0, 0, 0, 0]
    most = 0
    for a, b, h in permutations(range(1, 9), 3):
        _, steps = protect_two(set(range(18)), colors, set(range(1, 9)), a, b, h)
        counts = [x + y for x, y in zip(counts, steps)]
        most = max(most, sum(steps))
    assert all(counts)
    print(
        json.dumps(
            dict(
                shores=2,
                vertices=18,
                palette_triples=336,
                maximum_operations=most,
                first_edge_additions=counts[0],
                odd_path_gains=counts[1],
                candidate_pair_gains=counts[2],
                final_even_swaps=counts[3],
            ),
            indent=2,
        )
    )
