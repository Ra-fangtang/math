"""Finite closure for the Erdos-Gyarfas problem. Standard Python 3.10+, no packages.

Width 3 forbids 4, 8, 16. Width 4 also forbids 32.
Run: python closure.py 4
     python closure.py 3 --dump types3.json
An optional dump contains the actual pieces, each with boundary 0,...,b-1.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, combinations
import json

FILTER_LENGTHS = (4, 8, 16)
FILTER_LIMIT = max(FILTER_LENGTHS)


def canonical(graph, b):
    """Give a lossless adjacency code, separating boundary and interior by colour."""
    n = len(graph)

    def refine(colors):
        while True:
            rows = [(colors[u], tuple(sorted(colors[v] for v in adj)))
                    for u, adj in enumerate(graph)]
            ids = {x: i for i, x in enumerate(sorted(set(rows)))}
            old_count = len(set(colors))
            colors = [ids[x] for x in rows]
            if len(ids) == n:
                code = [0] * n
                for u, adj in enumerate(graph):
                    code[colors[u]] = (int(u < b), sum(1 << colors[v] for v in adj))
                return tuple(code)
            if len(ids) == old_count:
                break
        _, cell = min((size, c) for c, size in Counter(colors).items() if size > 1)
        return min(refine(colors[:i] + [n] + colors[i+1:])
                   for i, c in enumerate(colors) if c == cell)
    return refine([int(i < b) for i in range(n)])


def through(graph, x, k):
    """Find two simple half-paths through distinct interiors with the same ends."""
    paths = [(x, 1 << x)]
    for d in range(1, 17 if k == 4 else 9):
        if d == 9 and sum(len(row) >= 2 for row in graph) < 32:
            return False
        paths = [(v, m | (1 << v)) for u, m in paths for v in graph[u]
                 if not (m >> v & 1)]
        if d in (2, 4, 8, 16):
            at = [[] for _ in graph]
            for v, m in paths:
                interior = m ^ (1 << x) ^ (1 << v)
                for other in at[v]:
                    if (interior & other) == 0:
                        return True
                at[v].append(interior)
    return False


def profiles(graph, b):
    """Record simple path lengths through 14 for a sound early rejection test."""
    result = {}
    for x in range(b):
        lengths = [set() for _ in range(b)]
        clean = [set() for _ in range(b)]
        seen = {x}

        def search(u, depth, free):
            if u < b and u != x:
                lengths[u].add(depth)
                if free:
                    clean[u].add(depth)
                free = False
            if depth < FILTER_LIMIT - 2:
                for v in graph[u]:
                    if v not in seen:
                        seen.add(v)
                        search(v, depth + 1, free)
                        seen.remove(v)
        search(x, 0, True)
        for y in range(b):
            if x != y:
                result[x, y] = (frozenset(lengths[y]), frozenset(clean[y]))
    return result


@lru_cache(100000)
def conflicts(a, b):
    for any_lengths, clean_lengths in ((a[0], b[1]), (b[0], a[1])):
        if any(t - d in any_lengths for d in clean_lengths for t in FILTER_LENGTHS):
            return True
    return False


def attach(graph, child, mapping):
    """The only identifications are those of the boundary of child into the slots."""
    b = len(mapping)
    p = mapping + tuple(range(len(graph), len(graph) + len(child) - b))
    z = [row.copy() for row in graph] + [set() for _ in child[b:]]
    for i, row in enumerate(child):
        z[p[i]].update(p[j] for j in row)
    return z


def enumerate_pieces(k, verbose=False):
    # Slot 0 is the current vertex. 1,...,k are possible terminals of the parent.
    slots = tuple(range(k + 1))
    blank = [set() for _ in slots]
    pieces, known, prof = [], set(), []
    by_pair, by_size = defaultdict(list), defaultdict(list)
    joins = Counter()

    def finish(graph, degree):
        """Choose the new edges at 0. Drop empty slots and move 0 to the interior."""
        joins[degree] += 1
        # Test single new edges first. Their obstructions survive further additions.
        live = [i for i in slots[1:] if graph[i]]
        unused = [i for i in slots[1:] if not graph[i]]
        allowed = []
        for v in live:
            graph[v].add(0)
            graph[0].add(v)
            if not through(graph, 0, k):
                allowed.append(v)
            graph[v].remove(0)
            graph[0].remove(v)
        # Fresh slots can be permuted freely.
        for count in range(len(unused) + 1):
            for mask in range(1 << len(allowed)):
                chosen = [v for i, v in enumerate(allowed) if mask >> i & 1]
                neighbors = unused[:count] + chosen
                if len(neighbors) + len(graph[0]) < 3:
                    continue
                g = [row.copy() for row in graph]
                for v in neighbors:
                    g[v].add(0)
                    g[0].add(v)
                if len(chosen) >= 2 and through(g, 0, k):
                    continue
                order = [u for u in slots[1:] if g[u]]
                b = len(order)
                order += [0] + list(range(k + 1, len(g)))
                pos = {u: i for i, u in enumerate(order)}
                h = [{pos[v] for v in g[u]} for u in order]
                if b < 3:
                    raise RuntimeError(('Small boundary', b, h))
                key = canonical(h, b)
                if key not in known:
                    known.add(key)
                    pieces.append((h, b))

    def companions(first, mapping):
        # Enumerate all possible placements of another child with ID <= first.
        # If only 0 is common, place all other terminals in unused slots.
        used = set(mapping)
        free = sorted(set(slots) - used)
        for c in range(3, len(free) + 2):
            for j in by_size[c]:
                for p in permutations([0] + free, c):
                    if 0 in p:
                        yield j, p
        # Otherwise distinguish the smallest positive shared slot y.
        for y in sorted(used - {0}):
            sig = prof[first][mapping.index(0), mapping.index(y)]
            rest = [a for a in slots if a != 0 and (a not in used or a > y)]
            for other, bucket in by_pair.items():
                if conflicts(sig, other):
                    continue
                for j, u, v in bucket:
                    c = pieces[j][1]
                    if c - 2 > len(rest):
                        continue
                    for tail in permutations(rest, c - 2):
                        it = iter(tail)
                        p = tuple(0 if i == u else y if i == v else next(it)
                                  for i in range(c))
                        common = sorted(used.intersection(p))
                        if not any(conflicts(prof[first][mapping.index(s), mapping.index(t)],
                                             prof[j][p.index(s), p.index(t)])
                                   for s, t in combinations(common, 2)):
                            yield j, p

    def clash(j, p, r, q):
        return any(conflicts(prof[j][p.index(s), p.index(t)],
                             prof[r][q.index(s), q.index(t)])
                   for s, t in combinations(sorted(set(p).intersection(q)), 2))

    def extend(graph, choices, degree):
        finish(graph, degree)
        good = []
        for j, p in choices:
            g = attach(graph, pieces[j][0], p)
            if not any(graph[u] and through(g, u, k) for u in p):
                good.append((j, p))
        for i, (j, p) in enumerate(good):
            # Nondecreasing indices. Include i itself to allow repeats.
            tail = [(r, q) for r, q in good[i:] if not clash(j, p, r, q)]
            extend(attach(graph, pieces[j][0], p), tail, degree + 1)

    finish(blank, 0)
    cursor = 0
    while cursor < len(pieces):
        child, b = pieces[cursor]
        if verbose and cursor % 250 == 0:
            print('processed', cursor, 'found', len(pieces), flush=True)
        prof.append(profiles(child, b))
        by_size[b].append(cursor)
        for (u, v), pair in prof[-1].items():
            by_pair[pair].append((cursor, u, v))
        for x in range(b):
            # First child has maximum ID. Rename the outer slots in its boundary order.
            mapping = list(range(1, b))
            mapping.insert(x, 0)
            p = tuple(mapping)
            extend(attach(blank, child, p), list(companions(cursor, p)), 1)
        cursor += 1
    return pieces, joins


def record(g, b):
    return dict(b=b, n=len(g), edges=[[i, j] for i, row in enumerate(g)
                                      for j in sorted(row) if i < j])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width', type=int, choices=(3, 4))
    parser.add_argument('--dump')
    parser.add_argument('--verbose', action='store_true')
    args = parser.parse_args()
    pieces, joins = enumerate_pieces(args.width, args.verbose)
    print('width', args.width, 'pieces', len(pieces))
    print('calls by number of children', sorted(joins.items()))
    print('internal vertices | 3 terminals | 4 terminals')
    counts = Counter((len(g) - b, b) for g, b in pieces)
    for n in sorted({n for n,b in counts}):
        print(n, counts[n, 3], counts[n, 4])
    if args.dump:
        with open(args.dump, 'x', encoding='ascii') as f:
            json.dump([record(g, b) for g, b in pieces], f, separators=(',', ':'))
