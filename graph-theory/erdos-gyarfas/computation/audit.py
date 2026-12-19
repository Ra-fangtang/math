"""Independent checks of the retained pieces, plus small-graph regression tests.

Run python audit.py or python audit.py --workspace for the additional DFS.
This file does not import the closure algorithm. It checks positive membership
and graph properties. Exhaustiveness is checked by rerunning closure.py.
"""
from itertools import combinations
from pathlib import Path
from collections import defaultdict, Counter
import json
import sys
import sharp3
import sharp4

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def adjacency(n, edges):
    g = [set() for i in range(n)]
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v and v not in g[u], 'bad edge')
        g[u].add(v)
        g[v].add(u)
    return g


def small_cycles(g):
    """Find which of 4,8,16 occur by joining two half-paths at opposite ends."""
    found = set()
    for x in range(len(g)):
        active = [(x, 1 << x)]
        for depth in range(1, 9):
            active = [(w, mask | (1 << w)) for u, mask in active
                      for w in g[u] if w > x and not (mask >> w & 1)]
            if depth in (2, 4, 8) and 2*depth not in found:
                at = defaultdict(list)
                for v, mask in active:
                    inside = mask ^ (1 << x) ^ (1 << v)
                    if any(inside & old == 0 for old in at[v]):
                        found.add(2*depth)
                        break
                    at[v].append(inside)
    return found


def test_piece(row, k):
    n, b = row['n'], row['b']
    require(3 <= b <= k and b < n, 'terminal count')
    g = adjacency(n, row['edges'])
    for i in range(b):
        require(g[i] and min(g[i]) >= b, 'terminal incidence')
    require(all(len(g[i]) >= 3 for i in range(b, n)), 'interior degree')
    seen = {b}
    queue = [b]
    for u in queue:
        for v in g[u]:
            if v >= b and v not in seen:
                queue.append(v)
                seen.add(v)
    require(len(queue) == n-b, 'interior connectivity')
    require(not small_cycles(g), 'forbidden cycle')
    if k == 4:
        require(sum(len(a) >= 2 for a in g) <= 30, 'more than 30 nonleaves')
    # Each dump numbers its vertices with the last processed interior vertex first.
    for u in reversed(range(b, n)):
        require(len(g[u]) <= k, 'elimination width')
        for v, w in combinations(g[u], 2):
            g[v].add(w)
            g[w].add(v)
        for v in g[u]:
            g[v].remove(u)


def test_samples():
    # Compare independent half-path and full-path algorithms.
    cases = {'K3,3': (6, [(u, v) for u in range(3) for v in range(3, 6)]),
             'Heawood': (14, [(u, (u + 1) % 14) for u in range(14)] +
                              [(u, (u+5) % 14) for u in range(0, 14, 2)]),
             'sharp': (60, sharp3.generate()[0]),
             'sharp4': (122, sharp4.generate())}
    for n in range(3, 11):
        for r in range(1, (n-1)//2+1):
            cases[f'GP({n},{r})'] = 2*n, [(v, (v+1) % n) for v in range(n)] + [
                (v+n, n+(v+r) % n) for v in range(n)] + [(v, v+n) for v in range(n)]
    for name, (n, edges) in cases.items():
        g = adjacency(n, edges)
        half = small_cycles(g)
        full = {r for r in (4, 8, 16) if sharp3.cycle(dict(enumerate(g)), r)}
        require(half == full, name)
        if name in ('GP(5,2)', 'K3,3', 'Heawood', 'sharp', 'sharp4', 'GP(6,1)'):
            print(name, sorted(half))
    print('Samples checked', len(cases))


def check(filename, k, workspace=False):
    if workspace:
        sys.path.insert(0, str(HERE.parent))
        from verify_erdos_gyarfas import find_cycle_of_length
    rows = json.loads(filename.read_text(encoding='ascii'))
    sizes = Counter()
    for i, row in enumerate(rows):
        try:
            test_piece(row, k)
            if workspace:
                g = adjacency(row['n'], row['edges'])
                for length in (4, 8, 16, 32) if k == 4 else (4, 8, 16):
                    require(find_cycle_of_length(g, length) is None, f'C{length} via DFS')
        except ValueError as exc:
            raise ValueError(f'row {i}: {exc}') from exc
        sizes[row['b'], row['n'] - row['b']] += 1
    print(filename.name, len(rows), 'pieces checked')
    require(len(rows) == {3: 18, 4: 2460}[k], 'piece count')
    for b in range(3, k+1):
        print(b, 'terminals', sum(c for (t, n), c in sizes.items() if t == b),
              'largest interior', max(n for (t, n) in sizes if t == b))


if __name__ == '__main__':
    test_samples()
    for k in (3, 4):
        check(HERE / f'types{k}.json', k, '--workspace' in sys.argv)
    if '--workspace' in sys.argv:
        print('Original workspace DFS passed on both lists')
