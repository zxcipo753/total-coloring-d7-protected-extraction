#!/usr/bin/env python3
"""Verify cubic dependency components, finite relations and coloring witnesses."""

from collections import Counter, defaultdict, deque
from functools import lru_cache, reduce
from component_formula import encode
from itertools import combinations, product, permutations
import gzip
import json
from operator import and_
from pathlib import Path
import resource
import sys

ROOT = Path(__file__).resolve().parent
F = range(4)


def edge(u, v):
    return (u, v) if u < v else (v, u)


def lines(name):
    with gzip.open(ROOT / name, "rt") as stream:
        for line in stream:
            yield json.loads(line)


def adjacency(n, es):
    g = [set() for _ in range(n)]
    for u, v in es:
        assert 0 <= u < v < n and v not in g[u]
        g[u].add(v)
        g[v].add(u)
    return g


def graph_status(g):
    tick = 0
    entry = [-1] * len(g)
    low = entry[:]
    bridges = 0

    def visit(u, parent):
        nonlocal tick, bridges
        entry[u] = low[u] = tick
        tick += 1
        for v in g[u]:
            if v == parent:
                continue
            if entry[v] < 0:
                visit(v, u)
                low[u] = min(low[u], low[v])
                bridges += low[v] > entry[u]
            else:
                low[u] = min(low[u], entry[v])

    parts = 0
    for v in range(len(g)):
        if entry[v] < 0:
            parts += 1
            visit(v, -1)
    return parts, bridges


def total(f, es, cs, ncolors=5):
    used = [set() for _ in f]
    assert len(es) == len(cs) and all(0 <= b <= 4 for b in f)
    for (u, v), c in zip(es, cs):
        assert f[u] != f[v] and 0 <= c < ncolors
        for w in (u, v):
            assert c != f[w] and c not in used[w]
            used[w].add(c)
    return used


def mate_array(g, pairs, skip=None):
    mate = [-1] * len(g)
    for u, v in pairs:
        assert v in g[u] and mate[u] == mate[v] == -1
        mate[u], mate[v] = v, u
    assert [v for v, w in enumerate(mate) if w < 0] == ([] if skip is None else [skip])
    return mate


def fill_path(word, first, last):
    assert len(word) >= 2 and first not in word[:2]
    layers = [{first: None}]
    for i in range(1, len(word) - 1):
        step = {}
        for prev in layers[-1]:
            for c in F:
                if c not in (prev, word[i], word[i + 1]):
                    step[c] = prev
        layers.append(step)
    c = last
    assert c in layers[-1]
    sol = []
    for row in reversed(layers):
        sol.append(c)
        c = row[c]
    return sol[::-1]


def cycles(vertex_count, pairs):
    g = adjacency(vertex_count, sorted(pairs))
    assert all(len(nbr) == 2 for nbr in g)
    unseen = set(range(vertex_count))
    while unseen:
        u = min(unseen)
        vs = [u]
        prev = None
        while True:
            nxt = min(g[u] - {prev})
            if nxt == vs[0]:
                break
            vs.append(nxt)
            prev, u = u, nxt
        assert len(vs) >= 3
        unseen.difference_update(vs)
        yield vs


def close_circle(vs, labels):
    word = [labels[v] for v in vs] + [labels[vs[0]]]
    for p in F:
        if p in word[:2]:
            continue
        for q in F:
            if q not in (p, word[-1], word[-2]):
                try:
                    return fill_path(word, p, q)
                except AssertionError:
                    continue
    raise AssertionError("circle failed")


def sequential_solution(f, es, matching):
    # H has right vertices v (ordinary), left vertices x or a new node per
    # ordinary edge. Store its reference ranks, then run stable marriage
    # separately on the edges eligible for each of the three differences.
    xset = {i for i, c in enumerate(f) if c == 4}
    orig = {}
    ports = []
    left = defaultdict(list)
    right = defaultdict(list)
    rank = {}
    for u, v in es:
        if u in xset or v in xset:
            x, w = (u, v) if u in xset else (v, u)
            slots = [(("x", x), w, {1, 2, 3})]
        else:
            choices = {1, 2, 3} - {f[u] ^ f[v]}
            slots = [(("e", u, v), u, choices), (("e", u, v), v, choices)]
        inds = []
        for x, w, opts in slots:
            j = len(ports)
            ports.append((x, w, opts))
            left[x].append(j)
            right[w].append(j)
            inds.append(j)
            if (u, v) in matching:
                rank[j] = 3
        orig[u, v] = inds
    # Vertices in the residual two-factor of H all have degree two.
    neighbours = defaultdict(list)
    for j, (x, w, _) in enumerate(ports):
        if j not in rank:
            neighbours[x].append(j)
            neighbours["r", w].append(j)
    todo = set(range(len(ports))) - set(rank)
    while todo:
        j = min(todo)
        endpoint = ports[j][0]
        r = 1
        while j in todo:
            todo.remove(j)
            rank[j] = r
            r = 3 - r
            x, w, _ = ports[j]
            endpoint = ("r", w) if endpoint == x else x
            (k,) = (i for i in neighbours[endpoint] if i != j)
            j = k
        assert r == 1
    assigned = {}
    for c in (1, 2, 3):
        pref = {
            x: sorted(
                (j for j in ls if j not in assigned and c in ports[j][2]), key=rank.get
            )
            for x, ls in left.items()
        }
        q = deque(x for x in pref if pref[x])
        held = {}
        while q:
            x = q.popleft()
            if not pref[x]:
                continue
            j = pref[x].pop()
            w = ports[j][1]
            other = held.get(w)
            if other is None or rank[j] < rank[other]:
                held[w] = j
                if other is not None:
                    q.append(ports[other][0])
            else:
                q.append(x)
        for j in held.values():
            assigned[j] = c
    assert len(assigned) == len(ports)
    cs = []
    for e in es:
        values = {assigned[j] ^ f[ports[j][1]] for j in orig[e]}
        assert len(values) == 1
        cs.append(values.pop())
    total(f, es, cs, 4)


def verify_kernels():
    stats = Counter()
    topology = Counter()
    for d in lines("kernel_witnesses.jsonl.gz"):
        k = d["k"]
        heads = d["stars"]
        assert len(heads) == k and all(len(set(row)) == 3 for row in heads)
        assert len({r[2] for r in heads}) == k
        f = [4] * k + d["labels"]
        m = {}
        P = set()
        colors = iter(d["colors"])
        for x, star in enumerate(heads):
            for w in star:
                m[x, k + w] = next(colors)
            P.add((x, k + star[2]))
        for u, v, word in d["joins"]:
            assert word[0] == f[k + u] and word[-1] == f[k + v]
            assert all(a != b for a, b in zip(word, word[1:]))
            first, last = next(colors), next(colors)
            if len(word) == 2 and edge(k + u, k + v) in m:
                word = word * 2  # an alternating three-edge replacement
            assert u != v or len(word) >= 4
            path = [k + u, *range(len(f), len(f) + len(word) - 2), k + v]
            f.extend(word[1:-1])
            for (z, t), c in zip(zip(path, path[1:]), fill_path(word, first, last)):
                key = edge(z, t)
                assert key not in m and z != t
                m[key] = c
        assert next(colors, None) is None and len(d["colors"]) <= 7 * k
        es = sorted(m)
        g = adjacency(len(f), es)
        total(f, es, [m[e] for e in es], 4)
        factor = set(es) - P
        rings = list(cycles(len(f), factor))
        n = len(f)
        # Complete every remaining degree-two vertex by its partner in a
        # second copy. Greedy labels there use only 0..3, preserving |X|.
        pmates = {w for p in P for w in p}
        free = set(range(n)) - pmates
        fs = f[:]
        for v in range(n):
            unavailable = {fs[n + w] for w in g[v] if w < v}
            if v in free:
                unavailable.add(f[v])
            fs.append(next(c for c in F if c not in unavailable))
        m2 = m.copy()
        P2 = P | {(u + n, v + n) for u, v in P} | {(v, v + n) for v in free}
        for e in P2 - P:
            m2[e] = 4
        for ring in rings:
            rr = [v + n for v in ring]
            for (u, v), c in zip(zip(rr, rr[1:] + rr[:1]), close_circle(rr, fs)):
                m2[edge(u, v)] = c
        ee = sorted(m2)
        gg = adjacency(2 * n, ee)
        mate_array(gg, P2)
        assert all(len(nb) == 3 for nb in gg) and fs.count(4) == k
        total(fs, ee, [m2[e] for e in ee])
        assert {e for e in ee if m2[e] == 4} == P2 - P
        parts, bridges = graph_status(gg)
        stats["connected"] += parts == 1
        stats["connected_bridgeless"] += parts == 1 and bridges == 0
        if all(len({f[w] for w in g[x]}) == 1 for x in range(k)):
            sequential_solution(f, es, P)
            stats["independent_stable_matching"] += 1
        if d["style"] == "square-source":
            assert all(m[x, k + x] == 1 - f[k + x] for x in range(4))
        topology[k, d["style"]] += 1
    assert len(topology) == 30 and set(topology.values()) == {64}
    print(
        "kernel models expanded and cubically completed",
        sum(topology.values()),
        dict(stats),
    )


def verify_shores():
    by = Counter()
    sizes = []
    for d in lines("shore_witnesses.jsonl.gz"):
        f = d["f"]
        root = d["root"]
        es = list(map(tuple, d["edges"]))
        g = adjacency(len(f), es)
        assert graph_status(g) == (1, 0)
        assert all(len(nb) == 3 - (v == root) for v, nb in enumerate(g))
        p = set(map(tuple, d["P"]))
        mate_array(g, p, root)
        assert f.count(4) == d["k"] and min(f.count(c) for c in range(5)) >= 2
        assert {int(c) for c in d["solutions"]} == set(range(5)) - {f[root]}
        for s, (free, fixed) in d["solutions"].items():
            c = int(s)
            for sol in (free, fixed):
                assert c not in total(f, es, sol)[root]
            assert {e for e, q in zip(es, fixed) if q == c} == {
                (u, v) for u, v in p if c not in (f[u], f[v])
            }
            by[d["k"], d["family"]] += 1
        sizes.append(len(g))
    assert len(by) == 35 and set(by.values()) == {40}
    print(
        "shores",
        len(sizes),
        "order range",
        (min(sizes), max(sizes)),
        "legal pins",
        sum(by.values()),
        "edge witnesses",
        sum(by.values()) * 2,
    )


def verify_adversarial_ports():
    seen = set()
    nrows = 0
    for d in lines("port_witnesses.jsonl.gz"):
        nrows += 1
        es = list(map(tuple, d["edges"]))
        root = d["root"]
        groups = d["groups"]
        assert sorted(v for group in groups for v in group) == list(
            range(len(d["excluded"]))
        )
        g = adjacency(len(d["excluded"]), es)
        assert graph_status(g) == (1, 0) and all(
            len(nb) == 3 - (v == root) for v, nb in enumerate(g)
        )
        previous = []
        for f, sol in d["accepted"]:
            key = (tuple(es), root, tuple(f))
            assert key not in seen and f != d["excluded"]
            seen.add(key)
            assert f[root] == 1 and all(f.count(c) >= 2 for c in range(5))
            used = total(f, es, sol)
            assert 0 not in used[root]
            labels = [f[grp[0]] for grp in groups]
            assert all(all(f[v] == b for v in grp) for b, grp in zip(labels, groups))
            assert all(
                any(mask & (1 << c) for mask, c in zip(prev, labels))
                for prev in previous
            )
            previous.append(
                [
                    sum(1 << c for c in set.union(*(used[v] for v in grp)))
                    for grp in groups
                ]
            )
    assert nrows == 12 and len(seen) == 1920
    print(
        "adversarial port labelings with directly checked witness exclusion", len(seen)
    )


def mask_scc(xset, nbr, mate):
    # Contracting two-way walks through nonmatching incidences is equivalent
    # to keeping these arcs in both directions and retaining matching arcs R->X.
    vertices = set(xset)
    vertices.update(w for x in xset for w in nbr[x])
    fw = {v: {v} for v in vertices}
    bw = {v: {v} for v in vertices}
    for x in xset:
        for w in nbr[x]:
            fw[w].add(x)
            bw[x].add(w)
            if mate[x] != w:
                fw[x].add(w)
                bw[w].add(x)

    def reach(v, adj):
        seen = {v}
        todo = [v]
        while todo:
            v = todo.pop()
            for w in adj[v] - seen:
                seen.add(w)
                todo.append(w)
        return seen

    best = 0
    pending = set(xset)
    while pending:
        u = next(iter(pending))
        comp = reach(u, fw) & reach(u, bw)
        xs = comp & pending
        if any(mate[x] in comp for x in xs):
            best = max(best, len(xs))
        pending -= xs
    return best


def forced_squares(g, f, a):
    for r, nbr in enumerate(g):
        if all(f[x] == a for x in nbr):
            pairs = sum(bool((g[x] & g[y]) - {r}) for x, y in combinations(nbr, 2))
            if pairs >= 2:
                return True
    return False


def enumerate_best(g, f):
    domains = []
    for a in range(5):
        xs = {i for i, v in enumerate(f) if v == a}
        parts = []
        while xs:
            u = xs.pop()
            comp = {u}
            todo = [u]
            while todo:
                v = todo.pop()
                new = {w for r in g[v] for w in g[r]} & xs
                comp.update(new)
                xs -= new
                todo.extend(new)
            parts.append(tuple(sorted(comp)))
        domains.append(parts)

    @lru_cache(maxsize=8192)
    def value(comp, choices):
        return mask_scc(comp, g, dict(zip(comp, choices)))

    hist = Counter()
    match = [-1] * len(f)

    def rec():
        try:
            u = match.index(-1)
        except ValueError:
            scores = [
                max(value(part, tuple(match[x] for x in part)) for part in family)
                for family in domains
            ]
            hist[min(scores)] += 1
            return
        for v in sorted(g[u]):
            if match[v] < 0:
                match[u], match[v] = v, u
                rec()
                match[u] = match[v] = -1

    rec()
    return hist


def verify_matchings():
    records = {d["id"]: d for d in lines("matching_witnesses.jsonl.gz")}
    hist = Counter()
    for source in lines("cubic_instances.jsonl.gz"):
        d = records.pop(source["id"])
        f = source["f"]
        g = adjacency(len(f), source["edges"])
        p = mate_array(g, d["P"])
        bound = mask_scc([v for v, c in enumerate(f) if c == d["a"]], g, p)
        assert bound == d["bound"]
        if bound == 3:
            assert all(forced_squares(g, f, a) for a in range(5))
        elif bound:
            counts = enumerate_best(g, f)
            assert min(counts) == bound == 4 and sum(counts.values()) == 32768
            print(
                "exceptional record",
                d["id"],
                "per-P minimum over 5 colours",
                sorted(counts.items()),
            )
        hist[bound] += 1
    assert not records and hist == {0: 626, 3: 30, 4: 1}
    print("optimum over colours and all perfect matchings", sorted(hist.items()))


def xor_catalogue():
    # A support A, the first/last differences and the parity of multiplicities
    # determine both endpoint labels. Check the stated formula on a realizing
    # word for every parameter tuple without traversing an old closure.
    masks = set()
    for a in F:
        for bits in range(1, 8):
            support = [h for h in (1, 2, 3) if bits & (1 << (h - 1))]
            for i, j in product(support, repeat=2):
                for extra in range(1 << len(support)):
                    differences = (
                        [i]
                        + support
                        + [h for n, h in enumerate(support) if extra >> n & 1]
                        + [j]
                    )
                    word = [a]
                    for h in differences:
                        word.append(word[-1] ^ h)
                    b = word[-1]
                    formula = {
                        (u, v)
                        for u, v in product(F, repeat=2)
                        if u not in (a, a ^ i)
                        and v not in (b, b ^ j)
                        and ((u ^ a ^ i) != (v ^ b ^ j) or (u ^ a ^ i) in support)
                    }
                    observed = set()
                    for u, v in product(F, repeat=2):
                        if u not in word[:2]:
                            try:
                                fill_path(word, u, v)
                            except AssertionError:
                                continue
                            observed.add((u, v))
                    assert observed == formula
                    masks.add((a, b, frozenset(observed)))
    hist = Counter(len(r) for a, b, r in masks)
    assert hist == {2: 24, 3: 192, 4: 144}
    print("ordinary-path relations from difference supports", sorted(hist.items()))


def check_drup():
    data = json.loads(gzip.decompress((ROOT / "component_proofs.json.gz").read_bytes()))
    source = next(d for d in lines("cubic_instances.jsonl.gz") if d["id"] == data["id"])
    assert (
        data["edges"] == source["edges"]
        and data["f"] == source["f"]
        and data["limit"] == 3
    )
    assert set(data["instances"]) == set("01234")
    counts = []
    for color, instance in data["instances"].items():
        assert instance["cnf"] == encode(
            data["edges"], data["f"], int(color), data["limit"]
        )
        clauses = [tuple(sorted(set(c))) for c in instance["cnf"]]
        for step in instance["drat"]:
            tokens = step.split()
            delete = tokens[0] == "d"
            nums = list(map(int, tokens[int(delete) :]))
            assert nums[-1] == 0 and 0 not in nums[:-1]
            clause = tuple(sorted(set(nums[:-1])))
            if delete:
                clauses.remove(clause)
                continue
            # RUP: F plus the negation of the proposed clause yields a unit
            # propagation conflict. Each successful addition preserves UNSAT.
            assigned = {-v for v in clause}
            while True:
                changed = False
                conflict = any(-v in assigned for v in assigned)
                if conflict:
                    break
                for old in clauses:
                    if any(v in assigned for v in old):
                        continue
                    open_lits = [v for v in old if -v not in assigned]
                    if not open_lits:
                        conflict = True
                        break
                    if len(open_lits) == 1:
                        assigned.add(open_lits[0])
                        changed = True
                if conflict:
                    break
                assert changed, ("RUP failed", step)
            clauses.append(clause)
        assert instance["drat"][-1] == "0" and () in clauses
        counts.append(len(instance["drat"]))
    print("structural DRAT independently checked by RUP", counts, "steps", sum(counts))


def arm_table():
    # An arm starts at the still free x. Row z gives all colours reachable
    # at the opposite end if its first edge has colour z. Equal neighbouring
    # temporary labels are included. No ordinary-path library is used.
    start = {b: tuple(0 if z == b else 1 << z for z in F) for b in F}
    queue = deque((b, r, True) for b, r in start.items())
    seen = set(queue)
    while queue:
        b, r, direct = queue.popleft()
        for c in F:
            allowed = 15 ^ (1 << b) if b == c else 15 ^ (1 << b) ^ (1 << c)
            new = []
            for row in r:
                mask = 0
                for q in F:
                    if row & ~(1 << q):
                        mask |= (1 << q) & allowed
                new.append(mask)
            key = (c, tuple(new), False)
            if key not in seen:
                seen.add(key)
                queue.append(key)
    assert len(seen) == 264
    representatives = set()
    for b, r, direct in seen:
        if b:
            continue
        orbit = []
        for suffix in permutations((1, 2, 3)):
            perm = (0,) + suffix
            transformed = [0] * 4
            for z, row in enumerate(r):
                transformed[perm[z]] = sum(1 << perm[c] for c in F if row >> c & 1)
            orbit.append("".join(format(value, "x") for value in transformed))
        representatives.add(min(orbit))
    assert representatives == set(
        (
            "0246 0248 0266 0666 0ca6 0cae 0cee 0eee 2066 "
            "6064 6066 6420 6460 6660 6ee0 e06a e06e e0ee"
        ).split()
    )
    matrices = {}
    for b in F:
        opts = [(r, d) for c, r, d in seen if c == b]
        for i, (r, d) in enumerate(opts):
            for s, e in opts[i:]:
                if d and e:
                    continue
                rows = [0] * 4
                for h, q in product(F, repeat=2):
                    if q == b:
                        continue
                    p, t = [c for c in F if c not in (q, b)]
                    if any(
                        z != w
                        and h not in (z, w)
                        and (
                            (r[z] >> p & 1 and s[w] >> t & 1)
                            or (r[z] >> t & 1 and s[w] >> p & 1)
                        )
                        for z, w in product(F, repeat=2)
                    ):
                        rows[h] |= 1 << q
                m = tuple(rows)
                matrices[m] = b
                if not any(row >> j & 1 for j, row in enumerate(m)):
                    assert d or e
    expected = set()
    for b in F:
        full = 15 ^ (1 << b)
        expected.add(tuple(full & ~(1 << h) for h in F))
        for t in F:
            if t != b:
                expected.add(
                    tuple(
                        (full ^ (1 << t)) if h == b else (1 << t) if h == t else full
                        for h in F
                    )
                )
    nonconstant = {m for m in matrices if not reduce(and_, m)}
    assert (
        len(matrices) == 120
        and nonconstant == expected
        and all(all(m) for m in matrices)
    )
    for m in nonconstant:
        full = 15 ^ (1 << matrices[m])
        assert all(x | y == full for x, y in combinations(m, 2))
    print(
        "generalized arms",
        len(seen),
        "1-input/1-output matrices",
        len(matrices),
        "common column",
        len(matrices) - len(nonconstant),
        "exceptional",
        len(nonconstant),
    )


def square_and_prism():
    for a, b in product(range(3), repeat=2):
        possible = set()
        for c, d, e, f in product(range(3), repeat=4):
            if len({a, c, d}) == len({b, e, f}) == 3 and c != e and d != f:
                (p,) = set(range(3)) - {c, e}
                (q,) = set(range(3)) - {d, f}
                possible.add((p, q))
        assert possible == {(a, b), (b, a)}
    # This proper cubic instance obstructs per-ordinary-vertex symbol maps.
    f = [4, 0, 1, 0, 1, 2]
    data = {
        (0, 1): 1,
        (0, 2): 0,
        (1, 2): 2,
        (0, 3): 2,
        (1, 4): 4,
        (2, 5): 4,
        (3, 4): 3,
        (3, 5): 1,
        (4, 5): 0,
    }
    total(f, sorted(data), [data[e] for e in sorted(data)])
    print("two-wire relations and mixed-label triangular prism checked")


def barrier_instance(m):
    skeleton = {}
    for i in range(5):
        skeleton[edge(i, (i + 1) % 5)] = (i + 2) % 5
        skeleton[edge(5 + i, 5 + (i + 2) % 5)] = i
        skeleton[i, 5 + i] = (i + 4) % 5
    labels = [i % 5 for i in range(5)] + [(i + 1) % 5 for i in range(5)]
    sg = adjacency(10, sorted(skeleton))
    total(labels, sorted(skeleton), [skeleton[e] for e in sorted(skeleton)])
    # Rim length m is even. Remove upper right vertex 1.
    H = {}
    for i in range(m):
        H[edge(i, (i + 1) % m)] = i % 2
        H[edge(i + m, (i + 1) % m + m)] = i % 2
        H[i, i + m] = 2
    terminals = sorted(v if u == 1 else u for u, v in H if 1 in (u, v))
    p = []
    f = []
    data = {}
    socket = {}
    for j, a in enumerate(labels):
        b = (a + 1) % 5
        idx = {}
        for v in range(2 * m):
            if v != 1:
                idx[v] = len(f)
                f.append(a if (v % m + v // m) % 2 == 0 else b)
        local = {}
        match_rank = None
        for s, t in zip(sorted(sg[j]), terminals):
            socket[j, s] = idx[t]
            rank = H[edge(t, 1)]
            hue = skeleton[edge(j, s)]
            if hue != b:
                local[rank] = hue
            if s % 5 == j % 5:
                match_rank = rank
        remaining = set(range(5)) - {a, b} - set(local.values())
        for rank in range(3):
            if rank not in local:
                local[rank] = remaining.pop()
        for (u, v), rank in H.items():
            if 1 not in (u, v):
                e = edge(idx[u], idx[v])
                data[e] = local[rank]
                if rank == match_rank:
                    p.append(e)
    for (i, j), c in skeleton.items():
        e = edge(socket[i, j], socket[j, i])
        data[e] = c
        if i % 5 == j % 5:
            p.append(e)
    es = sorted(data)
    g = adjacency(len(f), es)
    assert graph_status(g) == (1, 0) and all(len(nb) == 3 for nb in g)
    for u, v in es:
        g[u].remove(v)
        g[v].remove(u)
        assert graph_status(g) == (1, 0)
        g[u].add(v)
        g[v].add(u)
    mate = mate_array(g, p)
    total(f, es, [data[e] for e in es])
    return [mask_scc([v for v, c in enumerate(f) if c == a], g, mate) for a in range(5)]


def main():
    if not __debug__:
        raise SystemExit("Run without -O: checks use assertions.")
    xor_catalogue()
    arm_table()
    check_drup()
    square_and_prism()
    for m in (4, 8, 16, 32):
        bounds = barrier_instance(m)
        assert min(bounds) >= m
        print(
            "Petersen replacement",
            m,
            "vertices",
            10 * (2 * m - 1),
            "displayed P, SCC sizes",
            bounds,
        )
    verify_matchings()
    verify_kernels()
    verify_shores()
    verify_adversarial_ports()
    scale = 1048576 if sys.platform == "darwin" else 1024
    print(
        "independent verification PASS; peak_RSS_MiB",
        round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / scale, 2),
    )


if __name__ == "__main__":
    main()
