"""Encode the existence of a perfect matching with bounded cyclic components."""

from itertools import combinations


def encode(es, labels, a, limit):
    ids = {}
    clauses = []

    def var(*key):
        if key not in ids:
            ids[key] = len(ids) + 1
        return ids[key]

    adj = [[] for _ in labels]
    for u, v in es:
        m = var("M", u, v)
        adj[u].append((v, m))
        adj[v].append((u, m))
    for star in adj:
        vs = [m for _, m in star]
        clauses.append(vs)
        clauses.extend([-m, -n] for m, n in combinations(vs, 2))
    unseen = {v for v, c in enumerate(labels) if c == a}
    while unseen:
        u = min(unseen)
        left = {u}
        stop = [u]
        while stop:
            x = stop.pop()
            for r, _ in adj[x]:
                for y, _ in adj[r]:
                    if labels[y] == a and y not in left:
                        left.add(y)
                        stop.append(y)
        unseen -= left
        if len(left) <= limit:
            continue
        left = sorted(left)
        for s in left:
            clauses.append([var("reach", s, s)])
            for x in left:
                for r, m in adj[x]:
                    rx, rr = var("reach", s, x), var("reach", s, r)
                    clauses.extend([[-rr, rx], [-rx, m, rr]])
        for x in left:
            close = var("close", x)
            for r, m in adj[x]:
                clauses.append([-m, -var("reach", x, r), close])
            together = []
            for y in left:
                if y != x:
                    same = var("same", min(x, y), max(x, y))
                    clauses.append([-var("reach", x, y), -var("reach", y, x), same])
                    together.append(same)
            clauses.extend(
                [-close, *(-v for v in group)]
                for group in combinations(together, limit)
            )
    return clauses
