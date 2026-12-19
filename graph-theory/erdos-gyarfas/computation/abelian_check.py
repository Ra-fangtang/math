"""Exact finite checks for abelian.md. Python 3.9+, no dependencies.

Default: run checks. With --edges: emit the 509-sheet test graph, one pair
per line. It contains C32 and is not a counterexample.
"""
from collections import defaultdict
from itertools import product
import sys


def require(condition):
    if not condition:
        raise AssertionError("check failed")


def reverse(path):
    return path[::-1]


def walk(*pieces):
    result = [pieces[0][0]]
    for path in pieces:
        require(result[-1] == path[0])
        result.extend(path[1:])
    return result


def cochain(triples, mod):
    volt = {}
    for a, b, val in triples:
        require(a != b and (a, b) not in volt)
        volt[a, b], volt[b, a] = val % mod, -val % mod
    return volt


def lift(path, volt, mod):
    sheet = 0
    result = [(path[0], sheet)]
    for a, b in zip(path, path[1:]):
        sheet = (sheet + volt[a, b]) % mod
        result.append((b, sheet))
    return result


def witness(A, D, B, volt, mod):
    """Construct and explicitly validate one lifted simple cycle."""
    u, v = (lift(P, volt, mod)[-1][1] for P in (A, B))
    if not u or not v:
        path = A if not u else B
    elif u in (v, -v % mod):
        path = walk(A, D, reverse(B) if u == v else B, reverse(D))
    else:
        path = walk(A, D, B, reverse(D), reverse(A), D, reverse(B), reverse(D))
    seq = lift(path, volt, mod)
    require(seq[0] == seq[-1] and len(set(seq[:-1])) == len(seq) - 1)
    return seq[:-1]


def local_checks():
    cases = 0
    for a, d, b in [(4, 4, 4), (4, 2, 8), (8, 8, 8), (16, 16, 16),
                    (8, 1, 8), (8, 3, 8), (8, 4, 8)]:
        A = list(range(a)) + [0]
        D = [0] + list(range(a, a + d))
        B = list(range(D[-1], D[-1] + b)) + [D[-1]]
        for m in range(1, 12):
            for u, v, t in product(range(m), repeat=3):
                triples = [(x, y, z if i == 0 else 0)
                           for P, z in [(A, u), (B, v), (D, t)]
                           for i, (x, y) in enumerate(zip(P, P[1:]))]
                seq = witness(A, D, B, cochain(triples, m), m)
                require(len(seq) in (a, b, a + b + 2*d, 2*(a + b + 2*d)))
                cases += 1
    print("Normalized cyclic dumbbell assignments checked:", cases)


def tree_spectrum():
    """Meet in the middle on the 4-regular tree with a square at each node.

    The address w is a reduced word in four involutions. Matching port i
    joins w to w*i at port i. Each oriented base edge gets its own integer
    coordinate. Two paths with identical endpoint and net vector can be
    joined if their lifted interiors are disjoint. Length <= 24 suffices.
    """
    def adjacent(w, i):
        yield w, (i+1) % 4
        yield w, (i-1) % 4
        yield (w[:-1] if w and w[-1] == i else w+(i,)), i

    root = ((), 0)
    paths = defaultdict(list)
    spectrum = set()

    def search(at, net, used, depth):
        if depth >= 2:
            key = (depth, at, net)
            for other in paths[key]:
                if len(other & used) == 2:
                    spectrum.add(2 * depth)
            paths[key].append(used)
        if depth == 12:
            return
        for nxt in adjacent(*at):
            a, b = sorted((at, nxt))
            delta = dict(net)
            count = delta.get((a, b), 0) + (1 if at == a else -1)
            if count:
                delta[a, b] = count
            else:
                del delta[a, b]
            nv = frozenset(delta.items())
            site = (nxt, nv)
            if site not in used:
                search(nxt, nv, used | {site}, depth + 1)

    search(root, frozenset(), {(root, frozenset())}, 0)
    require(spectrum == {20})
    print("Square tree, exact edge-neutral lifted spectrum through 24:", sorted(spectrum))


MOD = 509
PORTS = [(3, 1, 2, 4), (0, 2, 4, 3), (0, 3, 1, 4), (1, 0, 4, 2), (2, 0, 3, 1)]
LABELS = [338, 288, 27, 64, 150, 464, 384, 318, 245, 377, 5, 402, 157, 470, 277,
          39, 59, 120, 252, 25, 24, 315, 192, 486, 97, 160, 214, 249, 192, 335]


def port(i, j):
    return 4*i + PORTS[i].index(j)


def example():
    edges = [(4*i+j, 4*i+(j+1) % 4) for i in range(5) for j in range(4)]
    edges += [(port(i, j), port(j, i)) for i in range(5) for j in range(i+1, 5)]
    require(len(edges) == len(LABELS))
    return [(a, b, z) for (a, b), z in zip(edges, LABELS)]


def edge_list():
    for a, b, z in example():
        for s in range(MOD):
            yield a*MOD+s, b*MOD+(s+z) % MOD


def finite_check():
    n = 20*MOD
    adj = [set() for _ in range(n)]
    for x, y in edge_list():
        require(x != y and y not in adj[x])
        adj[x].add(y)
        adj[y].add(x)
    require(all(len(row) == 3 for row in adj))
    seen = {0}
    queue = [0]
    for x in queue:
        for y in adj[x] - seen:
            seen.add(y)
            queue.append(y)
    require(len(seen) == n)

    def visit(s, x, path, k):
        if k == 1:
            return s in adj[x]
        return any(visit(s, y, path | {y}, k-1) for y in adj[x] if y not in path)

    # Translation of the sheet preserves adjacency, so one start per fibre
    # suffices. This checks simple cycles on the explicit lifted graph.
    for k in (4, 8, 16):
        for s in range(0, n, MOD):
            require(not visit(s, s, {s}, k))
    A = [port(3, 0)] + [12+(port(3, 0)+j) % 4 for j in range(1, 5)]
    B = [port(2, 0)] + [8+(port(2, 0)+j) % 4 for j in range(1, 5)]
    D = [A[0], 0, 1, 2, B[0]]
    seq = [x*MOD+s for x, s in witness(A, D, B, cochain(example(), MOD), MOD)]
    require(len(seq) == len(set(seq)) == 32)
    require(all(y in adj[x] for x, y in zip(seq, seq[1:] + seq[:1])))
    print("Cyclic example:", n, "vertices, connected, simple, cubic. No C4, C8 or C16.")
    print("C32:", *seq)


if __name__ == "__main__":
    if sys.argv[1:] == ["--edges"]:
        for u, v in edge_list():
            print(u, v)
    elif len(sys.argv) == 1:
        local_checks()
        tree_spectrum()
        finite_check()
    else:
        raise SystemExit("Usage: python abelian_check.py [--edges]")
