"""Check explicit edge colorings, matching duals and local repair distances."""

from itertools import combinations, product
from pathlib import Path
import gzip
import json

F = set(range(5))


def valid(edges, f, colours, h=None, proper_labels=True):
    assert len(edges) == len(set(map(tuple, edges))) == len(colours)
    used = [set() for _ in f]
    deg = [0] * len(f)
    for j, ((u, v), c) in enumerate(zip(edges, colours)):
        assert 0 <= u < v < len(f)
        deg[u] += 1
        deg[v] += 1
        if proper_labels:
            assert f[u] < 0 or f[v] < 0 or f[u] != f[v]
        if h == j:
            assert c == 5
            continue
        assert c in F and c not in (f[u], f[v])
        for w in (u, v):
            assert c not in used[w]
            used[w].add(c)
    assert all(d + (b >= 0) <= 4 for b, d in zip(f, deg))
    return used


class CheckMoves:
    def __init__(self, es, f):
        self.es = list(map(tuple, es))
        self.f = f
        self.inc = [{j for j, e in enumerate(self.es) if v in e} for v in range(len(f))]
        self.touch = [
            set.union(*(self.inc[v] for v in e)) - {j} for j, e in enumerate(self.es)
        ]

    def fill(self, s, h):
        u, v = self.es[h]
        return F - {self.f[u], self.f[v]} - {s[i] for i in self.touch[h]}

    def adjacent(self, s, h):
        for j in self.touch[h]:
            c = s[j]
            (far,) = set(self.es[h]) - set(self.es[j])
            if c == self.f[far] or any(s[k] == c for k in self.inc[far]):
                continue
            t = list(s)
            t[h], t[j] = c, 5
            yield ("pivot", h, j), tuple(t), j
        for a, b in combinations(range(5), 2):
            todo = {j for j, c in enumerate(s) if c in (a, b)}
            while todo:
                first = min(todo)
                comp = {first}
                stack = [first]
                todo.remove(first)
                while stack:
                    new = self.touch[stack.pop()] & todo
                    comp |= new
                    todo -= new
                    stack.extend(new)
                t = list(s)
                ok = True
                for j in comp:
                    c = a + b - s[j]
                    if c in (self.f[self.es[j][0]], self.f[self.es[j][1]]):
                        ok = False
                        break
                    t[j] = c
                if ok:
                    yield ("kempe", a, b, first), tuple(t), h

    def witness(self, s, moves, fill):
        s = tuple(s)
        h = s.index(5)
        valid(self.es, self.f, s, h)
        assert not self.fill(s, h)
        for m in moves:
            matched = [(t, k) for tag, t, k in self.adjacent(s, h) if tag == tuple(m)]
            assert len(matched) == 1
            s, h = matched[0]
            valid(self.es, self.f, s, h)
        assert fill in self.fill(s, h)
        t = list(s)
        t[h] = fill
        valid(self.es, self.f, t)


def components(vertices, edges):
    unseen = set(vertices)
    neighbors = {v: set() for v in unseen}
    for u, v in edges:
        if u in unseen and v in unseen:
            neighbors[u].add(v)
            neighbors[v].add(u)
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            size += 1
            added = neighbors[stack.pop()] & unseen
            unseen.difference_update(added)
            stack.extend(added)
        yield size


def check_deficiencies():
    for record in json.loads(Path("deficiency_examples.json").read_text()):
        edges = {tuple(e) for e in record["edges"]}
        labels = record["f"]
        valid(record["edges"], labels, record["colors"])
        plain = record["ordinary_four_edge_coloring"]
        assert set(plain) == set(range(4))
        valid(record["edges"], [-1] * len(labels), plain)
        for pair in combinations(edges, 2):
            assert list(components(range(len(labels)), edges.difference(pair))) == [
                len(labels)
            ]
        for a, certificate in enumerate(record["matching_cut_certificates"]):
            vertices = {i for i, f in enumerate(labels) if f != a}
            matching = certificate["matching"]
            covered = {v for e in matching for v in e}
            assert covered <= vertices and all(tuple(e) in edges for e in matching)
            assert len(covered) == 2 * len(matching)
            cut = set(certificate["cut"])
            assert cut <= vertices
            odd = sum(n % 2 for n in components(vertices - cut, edges))
            assert odd - len(cut) == len(vertices - covered) == record["expected"][a]
        print("order and certified deficiencies", len(labels), record["expected"])


def check_widths():
    for record in json.loads(Path("width_examples.json").read_text()):
        r, n = record["width"], record["n"]
        edges = {tuple(e) for e in record["edges"]}
        labels = record["labels"]
        b = r - 1
        blocks = 2 * r if r == 5 else 3
        offset = 1 + r if r == 5 else 1
        assert n == offset + 2 * b * blocks and len(edges) == len(record["edges"])
        expected = {(0, s) for s in range(1, offset)}
        for j in range(blocks):
            start = offset + 2 * b * j
            apex = 1 + j // 2 if r == 5 else 0
            expected.update(
                (start + i, start + b + k)
                for i in range(b)
                for k in range(b)
                if (i, k) != (0, 0)
            )
            expected.update([(apex, start), (apex, start + b)])
        assert expected == edges
        assert labels == [-1] * offset + ([0] * b + [1] * b) * blocks
        used = [set() for _ in labels]
        for (u, v), c in zip(
            record["edges"], record["width_edge_coloring"], strict=True
        ):
            for w in (u, v):
                assert c in range(r) and c not in used[w]
                used[w].add(c)
        assert max(len(s) + (f >= 0) for s, f in zip(used, labels)) == r
        print("verified obstruction template and plain coloring", r, n, len(edges))


def check_repair():
    d = json.loads(Path("repair_example.json").read_text())
    game = CheckMoves(d["edges"], d["f"])
    assert set(d["ordinary_four"]) == set(range(4)) and max(map(len, game.inc)) == 4
    valid(d["edges"], [-1] * len(d["f"]), d["ordinary_four"])
    game.witness(d["state"], d["moves"], d["fill"])
    wave = {tuple(d["state"])}
    seen = set(wave)
    for i, size in enumerate([1, 39, 760]):
        assert len(wave) == size and all(
            not game.fill(row, row.index(5)) for row in wave
        )
        if i < 2:
            wave = {
                new for row in wave for _, new, _ in game.adjacent(row, row.index(5))
            } - seen
            seen.update(wave)
    print("three-move repair, levels 1, 39, 760")


def check_fixed_matching():
    count = 0
    with gzip.open("cubic_instances.jsonl.gz", "rt") as stream:
        for line in stream:
            d = json.loads(line)
            es, labels = d["edges"], d["f"]
            matching = set(map(tuple, d["P"]))
            assert matching <= set(map(tuple, es))
            assert sorted(v for e in matching for v in e) == list(range(len(labels)))
            assert set(d["solutions"]) == set("01234")
            for key, colors in d["solutions"].items():
                a = int(key)
                valid(es, labels, colors)
                assert {tuple(e) for e, c in zip(es, colors) if c == a} == {
                    e for e in matching if all(labels[v] != a for v in e)
                }
                count += 1
    assert count == 3285
    print("fixed perfect-matching extensions", count)


def check_cyclic_covers():
    """Build the consecutive-triple covers, including both edge colorings."""
    for n in (12, 24):
        edges = []
        labels = [-1] * n
        ordinary = []
        extension = []
        for layer, offset in enumerate((0, 1, 2, 0)):
            d = layer + 1
            for i in range(offset, offset + n, 3):
                centers = [(i + k) % n for k in range(3)]
                triangle = list(range(len(labels), len(labels) + 3))
                types = [center % 4 for center in centers]
                labels.extend(types)
                spokes = [(j + d) % 5 for j in types]
                for u, v, c in zip(centers, triangle, spokes):
                    edges.append([u, v])
                    ordinary.append(layer)
                    extension.append(c)
                pairs = [(0, 1), (1, 2), (2, 0)]
                lists = [
                    F - {types[i], types[j], spokes[i], spokes[j]} for i, j in pairs
                ]
                inside = next(row for row in product(*lists) if len(set(row)) == 3)
                for (u, v), c, plain in zip(
                    pairs, inside, sorted(set(range(4)) - {layer})
                ):
                    edges.append(sorted((triangle[u], triangle[v])))
                    extension.append(c)
                    ordinary.append(plain)
        valid(edges, labels, extension)
        valid(edges, [-1] * len(labels), ordinary)
        assert all(sum(t == j for t in labels) == n for j in range(4))
        for j in range(4):
            assert all(
                all(labels[v] == j for u, v in edges if u == center)
                for center in range(j, n, 4)
            )
        # Every two-edge deletion preserves connectivity in the base cover.
        if n == 12:
            edge_set = set(map(tuple, edges))
            for cut in combinations(edge_set, 2):
                assert list(components(range(5 * n), edge_set.difference(cut))) == [
                    5 * n
                ]
        print("consecutive-triple cover", n, "centers and", len(labels), "vertices")


if __name__ == "__main__":
    check_widths()
    check_deficiencies()
    check_repair()
    check_fixed_matching()
    check_cyclic_covers()
