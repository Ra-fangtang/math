"""Small-instance checks for expansion.md. Run with assertions enabled.

All labels in the cycle test stand for actual triangle corners. In the
reservoir test, allow a larger deletion budget than the asymptotic theorem
and record where a small graph runs out of room.
"""
from collections import deque
from fractions import Fraction
from itertools import product


def lifted_cycle(r, bits):
    # Use a direct edge at each active vertex or switch to the opposite
    # length-two path, one vertex at a time.
    base = [(i, (i + 1) % r) for i in range(r)]
    corners = [[0, 0] for _ in range(r)]  # preceding, following
    for j, (u, v) in enumerate(base):
        if bits[j]:
            corners[u][1] = 1
        else:
            corners[v][0] = 2
    active = [i for i, (p, q) in enumerate(corners) if p != q]
    assert len(active) * 2 >= r
    edges = {frozenset((3*u+corners[u][1], 3*v+corners[v][0]))
             for u, v in base}
    edges.update(frozenset((3*i+p, 3*i+q))
                 for i in range(r) for p in range(3) for q in range(p))
    for k in range(len(active)+1):
        c = []
        for i, (p, q) in enumerate(corners):
            c.append(3*i+p)
            if i in active[:k]:
                c.append(3*i+3-p-q)
            if p != q:
                c.append(3*i+q)
        assert len(c) == len(set(c)) == r + len(active) + k
        assert all(frozenset((u, v)) in edges for u, v in zip(c, c[1:]+c[:1]))
    return 1+len(active)


def gp(m, a):
    return [(u, v) for i in range(m)
            for u, v in ((i, (i+1) % m), (i, m+i), (m+i, m+(i+a) % m))]


def subsets(bits):
    universe = bits
    while bits:
        yield bits
        bits = (bits-1) & universe


def vertices(s):
    while s:
        v = (s & -s).bit_length()-1
        yield v
        s ^= 1 << v


def reservoir(edges):
    n = 1 + max(max(e) for e in edges)
    full = (1 << n)-1
    adj = [0]*n
    for i, j in edges:
        assert i != j and (adj[i] >> j) & 1 == 0
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    delta = max(s.bit_count() for s in adj)

    def cut(s, area=full):
        return sum((adj[i] & (area ^ s)).bit_count() for i in vertices(s))

    def paths(root, area):
        q, paths = deque([root]), {root: [root]}
        while q:
            u = q.popleft()
            for v in vertices(adj[u] & area):
                if v not in paths:
                    q.append(v)
                    paths[v] = paths[u] + [v]
        assert len(paths) == area.bit_count()
        return paths

    small = [s for s in subsets(full) if 2*s.bit_count() <= n]
    assert len(set(subsets(full))) == full
    alpha = min(Fraction(cut(s), s.bit_count()) for s in small)
    beta = alpha/8
    diameter_bound, growth = 0, Fraction(1)
    while growth < n:
        growth *= 1+beta/delta
        diameter_bound += 2
    checks = cycles = failures = 0
    for budget in (1, 2, 3):
        eligible = [0]+[u for u in small if cut(u) <= beta*u.bit_count()+delta*budget]
        for root in range(n):
            prefix = 0
            for x in paths(root, full):
                prefix |= 1 << x
                eligible_here = [u for u in eligible
                                 if prefix & ~u == 0 and
                                 all(adj[v] & ~u == 0 for v in vertices(prefix))]
                if not eligible_here:
                    break
            R = prefix

            def prune(q):
                while q:
                    s = next((s for s in subsets(q)
                              if 2*s.bit_count() <= q.bit_count()
                              and cut(s, q) < beta*s.bit_count()), 0)
                    if not s:
                        break
                    q ^= s
                return q

            core = prune(full ^ R)
            p = []
            for step in range(budget+1):
                if 2*core.bit_count() <= n:
                    failures += 1
                    break
                checks += 1
                assert any(adj[a] & core for a in vertices(R))
                if not p:
                    a = next(a for a in vertices(R) if adj[a] & core)
                    p = [a, next(vertices(adj[a] & core))]
                assert len(set(p)) == len(p)
                assert all((R | core) >> x & 1 == 0 for x in p[1:-1])
                routes = paths(p[-1], core)
                assert max(map(len, routes.values())) <= diameter_bound+1
                if len(p) >= 3:
                    b = next(b for b in vertices(R) if adj[b] & core)
                    y = next(vertices(adj[b] & core))
                    c = p + routes[y][1:] + paths(b, R)[p[0]][:-1]
                    assert len(c) == len(set(c)) and len(c) >= 3
                    assert all(adj[u] >> v & 1 for u, v in zip(c, c[1:]+c[:1]))
                    assert len(c) - len(p) <= 2*diameter_bound
                    cycles += 1
                if step < budget:
                    core = prune(core ^ (1 << p[-1]))
                    if core:
                        p.extend(next(q for z, q in routes.items() if core >> z & 1)[1:])
    return str(alpha), checks, cycles, failures


if __name__ == "__main__":
    total = sum(lifted_cycle(r, bits) for r in range(3, 13)
                for bits in product((False, True), repeat=r))
    print("oriented rings 8184, simple lifts", total)
    for name, edges in [
            ("Petersen", gp(5, 2)), ("K3,3", [(u, v) for u in range(3) for v in range(3, 6)]),
            ("prism C6", gp(6, 1)), ("GP(7,2)", gp(7, 2)),
            ("Heawood", [(i, 7+(i+d) % 7) for i in range(7) for d in (0, 1, 3)])]:
        print(name, "(expansion, large cores, closed paths, trials reaching half or less)",
              reservoir(edges))
