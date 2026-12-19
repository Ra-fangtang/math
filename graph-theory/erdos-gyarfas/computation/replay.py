"""Check the stored list is closed, with a second enumeration of branch placements.

Shared with closure.py: cycle test, canonical codes and path profiles.
Different: fixed universe, explicit injection product, bit-set intersection,
least child first, recursive multiset traversal and edge selection.
"""
import json
from collections import Counter, defaultdict
from itertools import permutations, combinations
from pathlib import Path
import sys

from audit import adjacency
from closure import through, canonical, profiles


def replay(k):
    table = json.loads(Path(__file__).with_name(f'types{k}.json').read_bytes())
    graphs = [adjacency(a['n'], a['edges']) for a in table]
    types = {canonical(g, a['b']) for g, a in zip(graphs, table)}
    if len(types) != len(table) or any(a['b'] < 3 or a['b'] > k for a in table):
        raise ValueError('bad input types')
    slots = tuple(range(k+1))
    pairs = list(combinations(slots, 2))
    labels = []
    first = []
    for i, a in enumerate(table):
        b = a['b']
        start = len(labels)
        for p in permutations(slots, b):
            if 0 in p:
                if tuple(t for t in p if t) == tuple(range(1,b)):
                    first.append((len(labels), start))
                labels.append((i,p))
    total = len(labels)
    sig = [profiles(g, a['b']) for g, a in zip(graphs, table)]

    # One bit per labelled placement. Index a placement for each of its
    # terminal paths by endpoint slots, whether clean, and length.
    lookup = defaultdict(lambda: bytearray((total + 7)//8))

    def features(idx):
        i, p = labels[idx]
        for u, v in combinations(range(len(p)), 2):
            yield (min(p[u],p[v]), max(p[u],p[v])), sig[i][u,v]

    for idx in range(total):
        byte, bit = divmod(idx, 8)
        for pair, profile in features(idx):
            for mode, lengths in enumerate(profile):
                for d in lengths:
                    lookup[pair, mode, d][byte] |= 1 << bit
    masks = {key:int.from_bytes(val, 'little') for key,val in lookup.items()}
    del lookup
    taken = Counter()
    def compatible(idx, candidates):
        for pair, profile in features(idx):
            for mode, lengths in enumerate(profile):
                for d in lengths:
                    for length in (16,8,4):
                        if length >= d+2:
                            candidates &= ~masks.get((pair, 1-mode, length-d), 0)
                            if not candidates:
                                return 0
        return candidates

    def add(rows, idx):
        i,p = labels[idx]
        g = graphs[i]
        translate = p + tuple(range(len(rows), len(rows)+len(g)-len(p)))
        h = [set(row) for row in rows] + [set() for _ in g[len(p):]]
        for v, row in enumerate(g):
            for w in row:
                h[translate[v]].add(translate[w])
        return h

    def finish(rows, degree):
        taken[degree] += 1
        live = [t for t in slots[1:] if rows[t]]
        empty = [t for t in slots[1:] if not rows[t]]
        for size in range(len(live)+1):
            if len(rows[0])+size+len(empty) < 3:
                continue
            for choice in combinations(live, size):
                h = [row.copy() for row in rows]
                for t in choice:
                    h[t].add(0)
                    h[0].add(t)
                if choice and through(h, 0, k):
                    continue
                for n in range(len(empty)+1):
                    if len(h[0]) >= 3:
                        port = live + empty[:n]
                        order = port + list(range(k+1,len(h))) + [0]
                        pos = dict(zip(order,range(len(order))))
                        g = [{pos[v] for v in h[u]} for u in order]
                        if canonical(g, len(port)) not in types:
                            raise ValueError(('missing',len(port),g))
                    if n < len(empty):
                        h[0].add(empty[n])
                        h[empty[n]].add(0)

    def visit(rows, degree, candidates):
        finish(rows, degree)
        # Enumerate every nonincreasing sequence of placement indices.
        while candidates:
            i = candidates.bit_length()-1
            h = add(rows, i)
            if not any(through(h, v, k) for v in slots if rows[v] and v in labels[i][1]):
                visit(h, degree+1, compatible(i,candidates))
            candidates ^= 1 << i

    blank = [set() for t in slots]
    finish(blank, 0)
    for ii, (idx, start) in enumerate(first):
        # Take a child of smallest type ID and order its positive slots.
        visit(add(blank,idx), 1, compatible(idx,(1<<total)-(1<<start)))
        if ii % 2000 == 1999:
            print('first placements processed', ii+1, flush=True)
    print('width', k, 'closed', len(types), 'types;', total, 'placements;', sorted(taken.items()))


if __name__ == '__main__':
    for k in (3,4):
        if len(sys.argv)==1 or str(k) in sys.argv[1:]:
            replay(k)
