"""Finite lemmas of the marking proof. Standard library only; no host-graph census."""

import argparse
from collections import Counter
from functools import lru_cache
import gzip
from itertools import combinations, permutations, product
import json
from pathlib import Path

DATA = Path(__file__).with_name("marking_tables.json.gz")
C5 = tuple(range(5))
CYCLE = tuple((i, (i + 1) % 5) for i in C5)
PAIRS = (
    ("32302", "01202", "13013", "10121", "010-3"),
    ("01213", "31012", "12302", "23030"),
    ("01232", "20321", "32011", "13300"),
)


def near(mask):
    return {j for i in C5 if mask >> i & 1 for j in (i, (i - 1) % 5, (i + 1) % 5)}


@lru_cache(None)
def pairings(items):
    if not items:
        return ((),)
    x, *tail = items
    result = list(pairings(tuple(tail)))
    for j, y in enumerate(tail):
        result.extend(((x, y),) + z for z in pairings(tuple(tail[:j] + tail[j + 1 :])))
    return tuple(result)


def five_table():
    all_labels = (1 << 32) - 1

    @lru_cache(None)
    def respects(matching):
        return sum(
            1 << s for s in range(32) if all((s >> u ^ s >> v) & 1 for u, v in matching)
        )

    @lru_cache(None)
    def danger(occupied):
        return sum(
            1 << s
            for s in range(32)
            if not any(
                not occupied & (1 << a | 1 << b) and (s >> a ^ s >> b) & 1
                for a, b in CYCLE
            )
        )

    rows = []
    for x, y in product(range(32), repeat=2):
        if not (x | y):
            continue
        one = danger(0)
        for i in C5:
            if (x | y) >> i & 1:
                one |= danger(1 << i)
        legal = [(u, v) for u in C5 for v in C5 if u != v and x >> u & 1 and y >> v & 1]
        best = None
        for a, b in product(
            pairings(tuple(sorted(near(x)))), pairings(tuple(sorted(near(y))))
        ):
            lab = all_labels & respects(a) & respects(b)
            if not lab or lab & one:
                continue
            forbidden = [(u, v) for u, v in legal if lab & danger(1 << u | 1 << v)]
            if len(forbidden) <= 2 and (best is None or len(forbidden) < len(best[2])):
                best = (a, b, forbidden)
                if not forbidden:
                    break
        assert best is not None
        rows.append([x, y, *best])
    return rows


def window_groups(word):
    # Options are 2*site+direction, with directions 0 and 1.
    groups = {}
    for h in (0, 1):
        prev = -10
        first = None
        for i, s in enumerate(word):
            if s & (1 << h):
                if i - prev > 2:
                    first = 2 * i + h
                groups[2 * i + h] = first
                prev = i
    return groups


def make_window(word):
    groups = window_groups(word)
    best = None
    for size in (1, 2, 3):
        for tails in combinations(range(5), size):
            if any(y - x == 1 for x, y in zip(tails, tails[1:])):
                continue
            opts = [[z for z in groups if z // 2 in (t, t + 1)] for t in tails]
            covers = [
                set(z) for z in product(*opts) if len({groups[a] for a in z}) == len(z)
            ]
            if not covers:
                return [tails, []]
            for p in combinations(sorted(covers[0]), 2):
                rest = [c for c in covers if not set(p) <= c]
                shared = sorted(set.intersection(*rest)) if rest else []
                if not rest or len(shared) >= 2:
                    blocks = [p, tuple(shared[:2])] if rest else [p]
                    if best is None or len(blocks) < len(best[1]):
                        best = [tails, blocks]
    return best


def all_windows():
    return (
        z for z in product(range(4), repeat=6) if all(a | b for a, b in zip(z, z[1:]))
    )


def generate():
    d = dict(five=five_table(), six=[])
    for word in all_windows():
        cert = make_window(word)
        if cert is not None:
            d["six"].append([word, *cert])
    with open(DATA, "wb") as f:
        f.write(gzip.compress(json.dumps(d, separators=(",", ":")).encode(), mtime=0))


def audit_five(rows):
    seen = set()
    hist = Counter()
    overlap = 0
    for x, y, m, k, ex in rows:
        assert (x, y) not in seen and 0 <= x < 32 and 0 <= y < 32 and (x | y)
        seen.add((x, y))
        overlap += bool(x & y)
        for col_edges, mask in ((m, x), (k, y)):
            verts = [v for e in col_edges for v in e]
            assert len(verts) == len(set(verts)) and set(verts) <= near(mask)
        forbidden = set(map(tuple, ex))
        assert len(forbidden) <= 2 and all(
            a != b and x >> a & 1 and y >> b & 1 for a, b in forbidden
        )
        hist[len(forbidden)] += 1
        valid = 0
        for bits in product((0, 1), repeat=5):
            if any(bits[u] == bits[v] for u, v in m + k):
                continue
            valid += 1
            for a in [-1] + [i for i in C5 if x >> i & 1]:
                for b in [-1] + [i for i in C5 if y >> i & 1]:
                    if (a >= 0 and a == b) or (a, b) in forbidden:
                        continue
                    assert any(
                        u not in (a, b) and v not in (a, b) and bits[u] != bits[v]
                        for u, v in CYCLE
                    )
        assert valid
    assert len(seen) == 1023 and overlap == 781
    return dict(exclusions=dict(sorted(hist.items())), overlap_masks=overlap)


def audit_windows(rows):
    seen = set()
    hist = Counter()
    for word, tails, blocks in rows:
        word = tuple(word)
        assert word not in seen and len(word) == 6 and all(0 <= s < 4 for s in word)
        assert all(a or b for a, b in zip(word, word[1:]))
        seen.add(word)
        verts = [i for t in tails for i in (t, t + 1)]
        assert len(verts) == len(set(verts)) and set(verts) <= set(range(6))
        assert all(word[t] or word[t + 1] for t in tails) and len(blocks) <= 2
        # Independent construction of equivalence classes: graph connectivity
        # among occurrences of the same direction at distance one or two.
        opts = {
            2 * i + h for i, bits in enumerate(word) for h in (0, 1) if bits >> h & 1
        }
        pending = set(opts)
        parts = []
        while pending:
            z = pending.pop()
            group = {z}
            stack = [z]
            while stack:
                v = stack.pop()
                for w in list(pending):
                    if (v - w) % 2 == 0 and abs(v // 2 - w // 2) <= 2:
                        pending.remove(w)
                        group.add(w)
                        stack.append(w)
            parts.append(group)
        for p, q in blocks:
            assert p in opts and q in opts and all(not {p, q} <= g for g in parts)
        for chosen in product(*[[-1, *p] for p in parts]):
            occupied = {v // 2 for v in chosen if v >= 0}
            if any(p in chosen and q in chosen for p, q in blocks):
                continue
            assert any(t not in occupied and t + 1 not in occupied for t in tails)
        hist[len(blocks)] += 1
    bad = set(all_windows()) - seen
    runs = bad
    counts = [len(runs)]
    for _ in range(3):
        runs = {w + (a,) for w in runs for a in range(4) if w[-5:] + (a,) in bad}
        counts.append(len(runs))
    assert counts == [56, 48, 18, 0]
    return dict(
        certified=len(seen), exclusions=dict(sorted(hist.items())), bad_runs=counts
    )


def simple_cycle(vertices):
    return [
        tuple(sorted((u, v))) for u, v in zip(vertices, vertices[1:] + vertices[:1])
    ]


def incidence(edges, colors, palettes, target):
    assert len(set(edges)) == len(edges) and len(edges) == len(colors)
    used = [set() for _ in palettes]
    for (u, v), c in zip(edges, colors):
        if c is None:
            continue
        assert c in palettes[u] & palettes[v] and c not in used[u] | used[v]
        used[u].add(c)
        used[v].add(c)
    assert sum(c is not None for c in colors) == target


def spokes():
    # Normalize the incidence graphs by the proved dihedral classification.
    for variant, (rows, offset) in enumerate(zip(PAIRS, (0, 1, 2))):
        different = variant == 0
        n = 15 if different else 10
        es = []
        for v in range(0, n, 5):
            es += simple_cycle(list(range(v, v + 5)))
        es += [(i, 5 + (2 * i) % 5) for i in C5]
        es += [(i, (10 if different else 5) + (2 * i + offset) % 5) for i in C5]
        pal = [set(range(4)) for _ in range(n)]
        if different:
            pal[5:10] = [{0, 1, 2} for _ in C5]
            pal[10:15] = [{0, 1, 3} for _ in C5]
        incidence(
            es,
            [None if c == "-" else int(c) for c in "".join(rows)],
            pal,
            n + 10 - (1 if different else 0),
        )
    maps = [
        p
        for p in permutations(C5)
        if all((p[y] - p[x]) % 5 in (2, 3) for x, y in CYCLE)
    ]
    assert all(
        any(all(p[i] == (t + s * 2 * i) % 5 for i in C5) for t in C5 for s in (-1, 1))
        for p in maps
    )
    shared = sum(all(a != b for a, b in zip(p, q)) for p, q in product(maps, repeat=2))
    assert len(maps) == 10 and shared == 40
    mixed = 0
    for p in permutations(C5):
        for i in C5:
            x, y = p[i], p[(i + 1) % 5]
            first = [x, *sorted(set(C5) - {x, y}), y]
            # Complementary pentagon in the complete graph is the step-two cycle.
            complement = [first[(2 * j) % 5] for j in C5]
            outside = [5 + (i - j) % 5 for j in C5]
            es = simple_cycle(first) + simple_cycle(complement) + simple_cycle(outside)
            es += [(p[j], 5 + j) for j in C5]
            cs = [1, 0, 1, 0, None, 2, 3, 2, 3, None, 1, 0, 1, 0, 4]
            cs.extend(0 if j == i else (1 if j == (i + 1) % 5 else 4) for j in C5)
            incidence(es, cs, [set(range(5)) for _ in C5] + [{0, 1, 4} for _ in C5], 18)
            mixed += 1
    return dict(fork_distinct=len(maps) ** 2, fork_shared=shared, mixed=mixed)


def single_contacts():
    # A direction with contacts can have links only outside their closed
    # cyclic neighborhoods. Four supported sites then force a single type.
    for x in range(32):
        outside = sum(1 << j for j in C5 if j not in near(x))
        for y in range(32):
            if y & ~outside:
                continue
            if bin(x | y).count("1") >= 4:
                assert not x or not y
    counts = Counter()
    for word in product(range(7), repeat=5):  # 0,...,6 excludes all three at one site
        counts[any(bin(x).count("1") == 2 for x in word)] += 1
        for i, s in enumerate(word):
            claimed = {h for h in range(3) if s >> h & 1}
            free = {h for h in range(3) if not s >> h & 1}
            assert len(claimed) + len(free) == 3
    assert sum(counts.values()) == 16807 and counts[True] == 15783
    return dict(
        schematic_patterns_d7=sum(counts.values()),
        with_two_additional_single_directions=counts[True],
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--generate",
        action="store_true",
        help="rebuild the local finite witnesses before their independent readback",
    )
    if ap.parse_args().generate:
        generate()
    with gzip.open(DATA, "rt") as f:
        records = json.load(f)
    print(
        json.dumps(
            dict(
                double_pentagons=audit_five(records["five"]),
                double_windows=audit_windows(records["six"]),
                single_pentagons=single_contacts(),
                spokes=spokes(),
            ),
            indent=2,
        )
    )
