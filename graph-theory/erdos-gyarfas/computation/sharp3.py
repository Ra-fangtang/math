"""Generate and verify the 60-vertex sharpness example in treewidth3.md.

Running this script prints a plain edge list to stdout. The width certificate
and the exact checks of all candidate lengths go to stderr. No dependencies.
"""

from itertools import combinations
import sys


def y(start):
    """Return the three ports, nine edges, and interior order for Y."""
    p, q, r, a, b, aa, bb = range(start, start + 7)
    edges = [
        (a, aa), (aa, q), (q, a),
        (b, bb), (bb, r), (r, b),
        (p, a), (p, b), (aa, bb),
    ]
    return (p, q, r), edges, [a, b, aa, bb]


def z(start):
    (p1, q1, r1), e1, order1 = y(start)
    (p2, q2, r2), e2, order2 = y(start + 7)
    hub = start + 14
    edges = e1 + e2 + [(q1, q2), (r1, hub), (r2, hub)]
    return (p1, p2, hub), edges, order1 + order2 + [q1, r1, r2, q2]


def generate():
    ports, edges, order = [], [], []
    for i in range(4):
        triple, part, vertices = z(15 * i)
        ports.append(triple)
        edges.extend(part)
        order.extend(vertices)
    for i, j in [(0, 1), (2, 3)]:
        edges.extend(zip(ports[i][:2], ports[j][:2]))
        order.extend(ports[i][:2] + ports[j][:2])
    for i, j in [(1, 2), (3, 0)]:
        edges.append((ports[i][2], ports[j][2]))
    order.extend(triple[2] for triple in ports)
    return sorted((min(i, j), max(i, j)) for i, j in edges), order


def adjacency(n, edges):
    g = {v: set() for v in range(n)}
    for u, v in edges:
        if u == v or u not in g or v not in g or v in g[u]:
            raise ValueError(f"Invalid or duplicate edge {(u, v)}")
        g[u].add(v)
        g[v].add(u)
    return g


def width(g, order):
    if sorted(order) != sorted(g):
        raise ValueError("Invalid elimination order")
    h = {v: set(ns) for v, ns in g.items()}
    bound = 0
    for x in order:
        ns = h.pop(x)
        bound = max(bound, len(ns))
        for a, b in combinations(ns, 2):
            h[a].add(b)
            h[b].add(a)
        for a in ns:
            h[a].remove(x)
    return bound


def cycle(g, length):
    """A witness omits the repeated final vertex. None means exhaustive failure."""
    neighbors = {v: sorted(ns) for v, ns in g.items()}

    def visit(path, seen):
        v = path[-1]
        if len(path) == length:
            return path if path[0] in g[v] else None
        for w in neighbors[v]:
            if w > path[0] and w not in seen:
                result = visit(path + [w], seen | {w})
                if result is not None:
                    return result
        return None

    for start in g:
        result = visit([start], {start})
        if result is not None:
            return result
    return None


def verify():
    edges, order = generate()
    g = adjacency(60, edges)
    if {len(ns) for ns in g.values()} != {3} or width(g, order) != 3:
        raise ValueError("Degree or width check failed")
    print(f"n={len(g)}, m={len(edges)}, cubic, width bound 3", file=sys.stderr)
    print("Elimination order", *order, file=sys.stderr)
    length = 4
    while length <= len(g):
        found = cycle(g, length)
        if found is not None:
            if len(set(found)) != length or len(found) != length or not all(
                a in g[b] for a, b in zip(found, found[1:] + found[:1])
            ):
                raise ValueError("Invalid cycle witness")
        if (length in (4, 8)) != (found is None):
            raise ValueError(f"Unexpected result at length {length}")
        print(f"C{length}", found if found else "absent", file=sys.stderr)
        length *= 2
    return edges


if __name__ == "__main__":
    for edge in verify():
        print(*edge)
