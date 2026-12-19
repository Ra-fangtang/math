# A sharp power-of-two bound for abelian lifts of graphs built from cycles

## The result

Fix \(L=2^r\) with \(r\ge 2\). Let \(Q\) be any nonempty finite simple
\(L\)-regular graph. Replace each vertex \(i\) by an \(L\)-cycle \(R_i\),
assigning its \(L\) incident edges bijectively to the vertices of \(R_i\)
in any order. Each old edge now joins its two assigned vertices. Call
these edges **links**. They form a perfect matching. Write \(X\) for the
resulting simple cubic graph.

For a finite abelian group \(H\), label each directed edge \(xy\) of \(X\)
by \(\alpha(xy)\in H\), with \(\alpha(yx)=-\alpha(xy)\).
The lift has vertices \((x,s)\) and edges
\((x,s)(y,s+\alpha(xy))\) for each edge \(xy\) and each \(s\in H\).
Each base edge gives a matching between its two fibres, so this graph is
also simple and cubic.

**Theorem.** Every such lift has a simple cycle of length
\(L,\ 4L\) or \(8L\). The upper bound \(8L\) on the shortest power-of-two
cycle is sharp for every \(L\), even for connected cyclic lifts. In the
sharp examples below the set of all simple cycle lengths at most \(6L\)
is exactly

\[
\{4L+4\}\ \cup\ \{\,4L+4d: 3\le d\le L/2,\ d\in\mathbb Z\,\}.
\]

In particular these examples have girth \(4L+4\).

The argument uses the dumbbell walk of
[Kelley and Walker, ISIT 2008, Proposition 4.4](https://math.unl.edu/faculty/Kelley/Kelley_Walker_ISIT08.pdf#page=4).
A closed lift of that walk can repeat vertices when a ring voltage vanishes or two ring voltages coincide up to sign (for instance a connected three-sheet lift with zero voltage on one square yields only 4- and 12-cycles, never a simple 32-cycle). We therefore retain all three voltage cases and give the full sheet-by-sheet collision analysis and sharpness construction explicitly. The local dumbbell lemma and the upper bound \(L, 4L, 8L\) are also formally verified in Lean 4 ([Abelian.lean](../lean4/kernel/Abelian.lean)) for arbitrary abelian groups \(H\). No claim of priority is intended.

## A local lemma

Suppose two vertex-disjoint simple cycles \(A,B\) of lengths \(a,b\)
are joined by a simple path \(D\) of length \(d\ge1\) meeting the cycles
only in its endpoints \(x\in A,\ y\in B\). Fix orientations starting at
these endpoints, and direct \(D\) from \(x\) to \(y\). Put
\(M=a+b+2d\). Every abelian lift contains a simple cycle of length
\(a,b,M\) or \(2M\).

**Proof.** Write \(u,v,t\) for the respective voltage sums of \(A,B,D\).
The lift of a fixed path from sheet \(s\) has sheet \(s\) plus the
corresponding prefix sum at every step. In particular, two copies of the
same simple path lifted from distinct sheets are disjoint. This also
holds for the interiors of two consistently oriented copies of a simple
cycle. Superscript \(-1\) will mean reverse traversal.

1. If \(u=0\) or \(v=0\), the corresponding simple cycle lifts to a
   simple cycle of unchanged length, since its base vertices before
   return are all distinct.
2. Suppose both are nonzero and \(u=\pm v\). Orient \(B\) so that its
   voltage is \(-u\). The walk \(A D B D^{-1}\) closes in the lift.
   At \(x\) its two distinct sheets, ignoring the final return, are
   \(0,u\). At \(y\) they are \(t+u,t\). The two copies of \(D\), read
   from \(x\), start at distinct sheets. All other interiors project to
   disjoint sets, so the lifted cycle is simple of length \(M\).
3. Suppose \(u,v\ne 0\) and \(u\ne\pm v\). Lift the walk

   \[
   A D B D^{-1} A^{-1} D B^{-1} D^{-1}
   \]

   from \((x,0)\). Its total voltage is zero by commutativity. The four
   occurrences of \(x\) before return have sheets \(0,u,u+v,v\).
   These are pairwise distinct by the assumptions. At \(y\) the four
   sheets are the same set translated by \(t\). Reading each copy of
   \(D\) from \(x\) gives all four distinct starting sheets. Reading
   the two copies of \(A\) in the forward direction gives starting
   sheets \(0,v\). For \(B\) these are \(t+u,t\). The prefix-sum
   observation therefore excludes every interior collision. The lift
   is a simple cycle of length \(2M\). \(\square\)

## The upper bound

In any \(R_i\) choose two vertices two steps apart and use the
complementary arc of length \(L-2\). Their links lead to two distinct
cycles \(R_j,R_k\) different from \(R_i\), since \(Q\) has no loops
or parallel edges. The two links and this arc give the path \(D\) of
length \(L\) between them. The lemma with \(a=b=d=L\) gives the result.
The same proof works in any base containing this particular dumbbell.

## Sharp examples

**Step 1. Construct a finite connected simple \(L\)-regular graph \(Q\)
with girth greater than \(3L\).**

Take the finite set of words of length at most \(3L\) on \(L\) symbols
with no consecutive equal symbols, including the empty word. For each
symbol \(i\), pair each word \(w\) of length less than \(3L\) not
ending in \(i\) with \(wi\). These pairs are disjoint for fixed \(i\).
Let \(\sigma_i\) swap the words in each pair and fix all unpaired words.
Each \(\sigma_i\) is an involution. Applying any nonempty sequence of
at most \(3L\) symbols without consecutive repeats to the empty word
produces exactly that word, so the associated permutation is not the
identity.

Use as vertices the finite permutation group generated by these
involutions, with undirected edges \(g\)--\(g\sigma_i\) using products
in traversal order. The generators are nonidentity and distinct by
their action on the empty word. Thus there are exactly \(L\) distinct
neighbors at each vertex, and generation gives connectivity. A simple
cycle of length at most \(3L\) would give a product equal to the identity
without consecutive equal symbols, as a repeated involution immediately
retraces an edge. This contradicts the word test.

**Step 2. Choose cyclic voltages.**

Form \(X\) as in the theorem, number its \(m\) edges from \(0\) through
\(m-1\) with edge zero on a ring \(R_i\), and orient each edge once.
Put \(q=6L+1\). Use the additive cyclic group modulo \(q^m\) with
voltage \(q^j\) on the chosen orientation of edge \(j\).

The lift is connected. A traversal of the ring containing edge zero has
voltage \(\pm1\) modulo \(q\). This sum is coprime to \(q^m\), since
any prime dividing \(q^m\) divides \(q\), so its multiples reach all
sheets at the starting vertex. A fixed base path to each other vertex
then reaches every sheet there by translation.

If a lifted cycle has length at most \(6L\), its projected walk \(W\)
has signed traversal counts \(c_j\) satisfying

\[
\sum_{j=0}^{m-1}c_j q^j\equiv 0\pmod{q^m},
\qquad |c_j|\le 6L<q.
\]

Reduction modulo \(q\) gives \(c_0=0\). Divide by \(q\) and repeat to
get every \(c_j=0\). Thus every used edge is traversed equally often in
both directions, and at least twice in total. This argument also shows
that two disjoint rings have nonzero voltages unequal up to sign.
Indeed a single ring, or a signed sum of two such rings, has a nonzero
vector of signed counts in \(\{-1,0,1\}^m\).

**Step 3. Classify the support.**

Let \(F\) be the connected subgraph of \(X\) consisting of the edges used
by \(W\) and their endpoints. It has at most \(3L\) edges. There is no
immediate reversal in \(W\), including at its cyclic seam. Such a reversal
would traverse the same lifted matching edge back to the preceding
vertex, contrary to simplicity. Hence every vertex of \(F\) has degree
at least two in \(F\).

The used links project to a forest in \(Q\), since there are at most
\(3L\) of them. Each used link is therefore a bridge of \(F\).
An alternate path would project, after ignoring steps inside the rings,
to a walk joining the ends of its corresponding forest edge without
using that edge. Consequently each simple cycle of \(F\) is one complete
ring. There cannot be three complete rings, as they already use \(3L\)
edges and their connection requires additional edges.

There is a cycle in \(F\). A longest simple path has an endpoint with
at least two neighbors on the path, so a neighbor other than its
predecessor closes a cycle. If there were only one complete ring, then
\(F\) would consist solely of that ring. Indeed, any other edge lies
on no simple cycle and is a bridge, because an alternate path between
its ends would give a second cycle. A nonempty tree attached to the
ring would have a leaf off the ring, violating minimum degree two.
On a single ring a nonreversing walk must keep the same direction,
contradicting zero signed counts.

Thus \(F\) has exactly two complete rings. Contract them individually
to vertices, dropping their internal edges. Every remaining edge was
a bridge by the same alternate-path argument and stays a bridge, as
an alternate path after contraction could be expanded through the
rings. The resulting finite connected graph is a tree, whose only
possible leaves are the two contracted vertices. A longest path in the
tree has leaves as endpoints. If any vertex were outside it, a branch
farthest from the path would give a third leaf. Thus the tree is a
path. Undoing the contractions, \(F\) consists of the two rings and
a single connecting path of length \(d\ge1\).

**Step 4. Count the lengths and realize them.**

At each end of this connecting path a nonreversing walk must turn
around the ring at least once before it can return along the path.
Each visit makes an integer number of full laps, all in one direction
within the visit, as there is only one attachment vertex. The signed
counts give equally many laps in each direction on each ring. There
are at least two laps per ring. Four on one ring and two on the other
already cost \(6L\) edges before using the path. Thus each ring gets
exactly two laps in separate visits. There are four visits in cyclic
order, separated by exactly four traversals of the entire path.
The length is \(4L+4d\), so \(d\le L/2\).

Both the first and last edge of the path are links, since the two
ring edges at each endpoint already lie in its ring. Distinct links
cannot meet, excluding \(d=2\). For \(d=1\) take any single link.
For \(3\le d\le L/2\), take an arc of length \(d-2\) in a third ring
and use the links at its endpoints, which lead to distinct other rings.
In every case Step 2 gives the noncollision conditions of case 3 of
the local lemma. Its walk realizes \(4L+4d\). This proves the spectrum.

In particular there is no cycle of length at most \(4L\). The next
power of two is \(8L\), and the upper bound supplies it. \(\square\)

## Reproducible checks

Run [abelian_check.py](../computation/abelian_check.py) with Python 3.9 or newer.
No external package is required.

- The script tests 30,492 assignments on seven dumbbells, varying both
  ring voltages and the path voltage modulo each integer from 1 to 11.
  It checks distinct lifted vertices and closure directly.
- For \(L=4\) it enumerates simple paths of at most 12 edges from a root
  in the integer edge-coordinate lift of a tree of squares. Matching
  half-paths with the same endpoint and disjoint interiors yields
  exactly length 20 through 24. Every closed walk in this lift has even
  length by the zero signed counts. A simple cycle through the root
  splits into two such half-paths. Translation changes the starting sheet
  freely. The tree has the same rooted structure at each ring, and cyclic
  permutation of the four port names moves any starting port to zero.
- An independent finite example uses a 509-sheet cyclic lift of the
  square expansion of \(K_5\). The script generates its 15,270 edges,
  verifies connectivity, simplicity and cubic degree on 10,180 vertices,
  rules out lengths 4, 8 and 16 by direct search, and checks a specific
  simple 32-cycle. Sheet translation preserves all edges, so one starting
  vertex per fibre suffices. This example demonstrates sharpness at
  \(L=4\) separately from the large-girth construction. Its other short
  cycle lengths are not asserted to follow that construction's spectrum.
  Add the argument `--edges` to print its edge list alone.

## Referee check

The vulnerable step in the upper bound is simplicity when walking
along the connecting path four times. Equality of two connector sheets
would invalidate the length-\(2M\) witness. The first two cases handle
exactly those equalities. The sharpness argument separately needs the
projection of **used** links to be a forest. This follows from the
radix bound and the girth hypothesis on the chosen \(Q\), and is used
only to analyze the examples. General cubic graphs need not admit the
required projection or abelian voltages. The theorem leaves the general
Erdős–Gyárfás conjecture open.
