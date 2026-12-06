"""Independent finite proofs. Enumerate socket partitions and colour by direct backtracking."""

import itertools
from collections import Counter, defaultdict
from functools import lru_cache
import resource, sys

K = range(4)
POPCOUNT = tuple(bin(m).count("1") for m in range(16))


def partitions(sockets):
    blocks = []

    def rec(i):
        if i == len(sockets):
            yield tuple(tuple(b) for b in blocks)
            return
        x, m = sockets[i]
        for j in range(len(blocks)):
            b = blocks[j]
            if any(y == x for y, _ in b) or sum(t == m for _, t in b) >= (
                1 if m else 2
            ):
                continue
            b.append((x, m))
            yield from rec(i + 1)
            b.pop()
        blocks.append([(x, m)])
        yield from rec(i + 1)
        blocks.pop()

    yield from rec(0)


def components(nodes, adj):
    remain = set(nodes)
    result = []
    while remain:
        root = min(remain)
        seen = {root}
        stack = [root]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        remain -= seen
        result.append(seen)
    return result


def normalized(part, k):
    return min(
        tuple(
            sorted(
                (sum(1 << p[x] for x, b in row), next((p[x] for x, b in row if b), k))
                for row in part
            )
        )
        for p in itertools.permutations(range(k))
    )


def describe(key, k):
    n = len(key)
    zadj = [set() for _ in range(n + k)]
    stars = [[] for _ in range(k)]
    for j, (mask, mate) in enumerate(key):
        for x in range(k):
            if mask >> x & 1:
                stars[x].append(j)
                if x != mate:
                    zadj[x].add(k + j)
                    zadj[k + j].add(x)
    parts = components(range(k + n), zadj)
    idx = {v: i for i, S in enumerate(parts) for v in S}
    arrows = {i: set() for i in range(len(parts))}
    for j, (mask, mate) in enumerate(key):
        if mate != k:
            arrows[idx[k + j]].add(idx[mate])
    reach = {i: set(S) for i, S in arrows.items()}
    for _ in range(len(parts)):
        reach = {i: S.union(*(reach[j] for j in S)) for i, S in reach.items()}
    cyc = all(idx[y] in reach[idx[x]] for x in range(k) for y in range(k))
    gaps = []
    for S in parts:
        ends = [v - k for v in S if len(zadj[v]) == 1]
        if ends:
            assert len(ends) == 2 and min(ends) >= 0
            gaps.append(tuple(ends))
    return tuple(map(tuple, stars)), [len(zadj[k + j]) + 1 for j in range(n)], gaps, cyc


def colour(stars, options):
    used = [0] * len(options)

    def take(i):
        if i == len(stars):
            return True
        u, v, w = stars[i]
        A, B, C = [options[j] & ~used[j] for j in stars[i]]
        while A:
            p = A & -A
            A ^= p
            scan = B & ~p
            while scan:
                q = scan & -scan
                scan ^= q
                remaining = C & ~(p | q)
                while remaining:
                    r = remaining & -remaining
                    remaining ^= r
                    used[u] ^= p
                    used[v] ^= q
                    used[w] ^= r
                    if take(i + 1):
                        return True
                    used[u] ^= p
                    used[v] ^= q
                    used[w] ^= r
        return False

    return take(0)


def bad_geometry(stars, options):
    k = len(stars)
    if k != 3 or len(options) != 6 or any(POPCOUNT[m] != 2 for m in options):
        return False
    for i, star in enumerate(stars):
        opposite = tuple(set(stars[(i + 1) % 3]) & set(stars[(i + 2) % 3]))
        exclusive = set(star) - set(stars[(i + 1) % 3]) - set(stars[(i + 2) % 3])
        if (
            len(opposite) != 1
            or len(exclusive) != 1
            or options[opposite[0]] != options[exclusive.pop()]
        ):
            return False
    colours = set(options)
    return (
        len(colours) == 3
        and len({c for c in K if any((m >> c) & 1 for m in colours)}) == 3
    )


def check_clusters():
    for k in (1, 2, 3):
        sockets = [(x, m) for x in range(k) for m in (True, False, False)]
        shapes = {normalized(p, k) for p in partitions(sockets)}
        ct = Counter()
        for key in sorted(shapes):
            stars, lens, gaps, cyc = describe(key, k)
            # For k<=2 also test disconnected collections. For k=3 the proof
            # has already eliminated components with no triple recurrence.
            if k == 3 and not cyc:
                continue
            ct["shapes"] += 1
            for ls in itertools.product(
                *[[m for m in range(1, 16) if POPCOUNT[m] == d] for d in lens]
            ):
                if any(ls[i] == ls[j] for i, j in gaps):
                    continue
                ct["profiles"] += 1
                if not colour(stars, ls):
                    assert bad_geometry(stars, ls)
                    ct["bad"] += 1
        print("socket_partitions", k, dict(ct), flush=True)


def check_paths():
    # Relative colour at each end of a run is encoded by a bit in the
    # four-by-four transition matrix. Iterate products until no new matrix.
    states = {
        (u, v, sum(1 << (5 * p) for p in K if p not in (u, v)))
        for u in K
        for v in K
        if u != v
    }
    while True:
        new = set(states)
        for start, u, M in states:
            for v in K:
                if u == v:
                    continue
                R = 0
                for p in K:
                    tail = (M >> (4 * p)) & 15
                    for q in K:
                        if q != u and q != v and tail & ~(1 << q):
                            R |= 1 << (4 * p + q)
                new.add((start, v, R))
        if new == states:
            break
        states = new
    choices = defaultdict(set)
    for u, v, M in states:
        for b in range(16):
            if (M >> b) & 1:
                choices[u, v, b].add(M)
    # Six right vertices in the order shared01,shared12,shared20,leaf0,leaf1,leaf2.
    stars = ((0, 2, 3), (0, 1, 4), (1, 2, 5))
    bad = (6, 5, 3, 5, 3, 6)
    assert bad_geometry(stars, bad) and not colour(stars, bad)

    @lru_cache(maxsize=None)
    def check_interface(masks):
        return colour(stars, masks)

    pairings = {
        tuple(sorted(tuple(sorted(p[i : i + 2])) for i in range(0, 6, 2)))
        for p in itertools.permutations(range(6))
    }
    count = 0
    for f in itertools.product(*[[c for c in K if not (b >> c) & 1] for b in bad]):
        old = [(15 ^ (1 << c) ^ b).bit_length() - 1 for c, b in zip(f, bad)]
        for matching in pairings:
            available = [choices[f[i], f[j], 4 * old[i] + old[j]] for i, j in matching]
            # Test every actual matrix, including supersets of invertible and
            # partially free relations. Monotonicity is not used for coverage.
            for triple in itertools.product(*available):
                count += 1
                found = False
                ends = [[divmod(t, 4) for t in range(16) if M >> t & 1] for M in triple]
                for pins in itertools.product(*ends):
                    ls = [15 ^ (1 << c) for c in f]
                    for (i, j), (p, q) in zip(matching, pins):
                        ls[i] ^= 1 << p
                        ls[j] ^= 1 << q
                    if check_interface(tuple(ls)):
                        found = True
                        break
                assert found, (f, matching, triple)
    assert len(states) == 360 and len(pairings) == 15
    print(
        "all_unpruned_triple_run_matrices",
        count,
        "path_signatures",
        len(states),
        "interfaces_evaluated_by_backtracking",
        check_interface.cache_info().currsize,
        flush=True,
    )


def check_pin_rules():
    import random

    rng = random.Random(40562)
    ordinary = set(range(4))
    path_tests = 0
    ring_tests = 0
    for trial in range(1800):
        length = trial % 16
        labels = [rng.randrange(4)]
        for j in range(length):
            labels.append(rng.choice(sorted(ordinary - {labels[-1]})))
        for p in ordinary - {labels[0]}:
            difference = p ^ labels[0]
            reachable = {p}
            hit = False
            for u, v in zip(labels, labels[1:]):
                hit |= (u ^ v) == difference
                reachable = {
                    q for q in ordinary - {u, v} if any(k != q for k in reachable)
                }
            for q in ordinary - {labels[-1]}:
                predicted = (q ^ labels[-1]) != difference or hit
                assert predicted == any(h != q for h in reachable)
                path_tests += 1
        n = 3 + trial % 14
        col = [rng.randrange(5)]
        for j in range(1, n):
            available = set(range(5)) - {col[-1]}
            if j == n - 1:
                available.discard(col[0])
            col.append(rng.choice(sorted(available)))
        inner = [i for i in range(n) if col[i] != 4 and col[(i + 1) % n] != 4]
        for start in range(len(inner)):
            order = inner[start:] + inner[:start]
            first = order[0]
            for p in ordinary - {col[first], col[(first + 1) % n]}:
                reachable = {p}
                for i, j in zip(order, order[1:] + [first]):
                    opts = ordinary - {col[j], col[(j + 1) % n]}
                    if (i + 1) % n == j:
                        reachable = {q for q in opts if any(b != q for b in reachable)}
                    else:
                        reachable = {
                            q
                            for q in opts
                            if any(
                                {b, col[(i + 1) % n]} != {q, col[j]} for b in reachable
                            )
                        }
                assert p in reachable
                ring_tests += 1
    cycle = (0, 1, 0, 1)
    valid = [
        cs
        for cs in itertools.product(K, repeat=4)
        if all(
            cs[i] not in (cycle[i], cycle[(i + 1) % 4]) and cs[i] != cs[(i + 1) % 4]
            for i in range(4)
        )
    ]
    assert len(valid) == 2 and all(cs[0] == cs[2] for cs in valid)
    print(
        "pinned_path_pairs_and_inner_ring_pins",
        path_tests,
        ring_tests,
        "four_cycle_opposite_conflict",
        True,
        flush=True,
    )


if __name__ == "__main__":
    check_pin_rules()
    check_clusters()
    check_paths()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(
        "peak_RSS_MiB", round(rss / (1048576 if sys.platform == "darwin" else 1024), 1)
    )
