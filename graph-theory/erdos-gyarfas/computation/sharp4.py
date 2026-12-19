"""Generate the cubic 122-vertex sharpness graph and verify every dyadic length.

Run python sharp4.py > edges.txt (plain pairs on stdout, checks on stderr).
Only the Python standard library is used.
"""
from itertools import combinations
import sys

# Entry i gives the neighbours j > i in ONE copy.
RIGHT = [
    (12, 16), (21, 49), (29, 32, 42), (40, 44), (14, 57, 60), (11, 23, 31),
    (10, 18, 19), (11, 12, 13), (9, 10, 13), (10, 11), (), (), (13,), (),
    (17, 18), (16, 17, 19), (17,), (), (19,), (), (25, 26, 28), (24, 25),
    (23, 24, 26), (24,), (), (26,), (), (30, 31, 32), (29, 30), (30,), (),
    (32,), (), (39, 51, 59), (38, 46, 47), (39, 40, 41), (37, 38, 41),
    (38, 39), (), (), (41,), (), (45, 46), (44, 45, 47), (45,), (), (47,),
    (), (53, 54, 56), (52, 53), (51, 52, 54), (52,), (), (54,), (),
    (58, 59, 60), (57, 58), (58,), (), (60,), ()
]
PORTS = (0, 1, 3)
PATHS = {
    32: [0, 16, 15, 19, 18, 14, 4, 57, 56, 48, 54, 50, 51, 52, 49, 1],
    64: [0, 16, 17, 14, 18, 19, 6, 10, 9, 8, 13, 12, 7, 11, 5, 23, 24, 22,
         26, 20, 28, 29, 30, 27, 31, 32, 2, 42, 45, 43, 44, 3]
}


def generate():
    return sorted([(i+t, j+t) for t in (0, 61) for i, row in enumerate(RIGHT)
                   for j in row] + [(v, v+61) for v in PORTS])


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def distances(g, v, n):
    d = {v: 0}
    queue = [v]
    for i in queue:
        for j in g[i]:
            if j < n and j not in d:
                queue.append(j)
                d[j] = 1 + d[i]
    return d


def find(g, length):
    """Exhaust all simple paths of length length-1 from their smallest vertex."""
    def search(path, used):
        if len(path) == length:
            return path if path[0] in g[path[-1]] else None
        for w in g[path[-1]]:
            if w > path[0] and w not in used:
                hit = search(path + [w], used | {w})
                if hit:
                    return hit
        return None

    for x in range(len(g)):
        hit = search([x], {x})
        if hit:
            return hit
    return None


def verify():
    edges = generate()
    g = [set() for _ in range(122)]
    require(len(RIGHT) == 61, 'wrong copy size')
    for u, v in edges:
        require(0 <= u < v < 122 and v not in g[u], 'bad edge')
        g[u].add(v)
        g[v].add(u)
    require(all(len(row) == 3 for row in g), 'not cubic')
    require(len(distances(g, 0, 122)) == 122, 'not connected')
    d = [distances(g, v, 61)[w] for v, w in combinations(PORTS, 2)]
    require(d == [8, 11, 8], 'unexpected port distances')
    h = [row.copy() for row in g]
    width = 0
    for u in reversed(range(122)):
        width = max(width, len(h[u]))
        for v, w in combinations(h[u], 2):
            h[v].add(w)
            h[w].add(v)
        for v in h[u]:
            h[v].remove(u)
    require(width == 4, 'width certificate failed')
    print('n=122, m=183, simple connected cubic, descending order width 4,',
          'port distances', d, file=sys.stderr)
    for k in range(2, len(g).bit_length()):
        length = 1 << k
        if length in PATHS:
            p = PATHS[length]
            cycle = p + [v+61 for v in reversed(p)]
            require(len(cycle) == len(set(cycle)) == length, 'length or repetition')
            require(all(v in g[u] for u, v in zip(cycle, cycle[1:] + cycle[:1])),
                    'witness edge missing')
            print(f'C{length}', cycle, file=sys.stderr)
        else:
            require(find(g, length) is None, 'unexpected short dyadic cycle')
            print(f'C{length} absent', file=sys.stderr)
    return edges


if __name__ == '__main__':
    for edge in verify():
        print(*edge)
