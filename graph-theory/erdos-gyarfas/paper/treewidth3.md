# Four, eight or sixteen at treewidth three

**Theorem.** Every nonempty finite simple undirected graph of treewidth at most three and minimum degree at least three has a simple cycle of length 4, 8 or 16. The bound 16 is sharp, even for connected cubic graphs.

We prove a stronger statement about a connected part of a graph with a specified boundary. All path and cycle lengths count edges. Throughout the proof, a forbidden cycle means a simple cycle of length 4, 8 or 16. Chords are allowed.

For context, [MathLab, Theorem 3.1](https://hexagonmath.org/pdf/2612.01080v1#page=5) treats pathwidth at most three and obtains 4 or 8. The one-child cases below are related to that argument. The main issue for tree decompositions is how several components can meet the same bag. The proof below is self-contained.

## 1. Statement with a boundary

A tree decomposition is a finite tree with a set of graph vertices, called a bag, at each node. Every vertex belongs to a bag, every edge has both ends together in some bag, and the nodes whose bags contain any fixed vertex form a connected subtree. The width is the maximum bag size minus one. Treewidth is the least width over such decompositions.

Partition the vertices of a graph into a nonempty interior \(I\) and a set \(P\) of terminals, subject to these conditions.

* The subgraph on \(I\) is connected. Every vertex of \(I\) has degree at least three in the whole graph.
* There are no terminal-terminal edges. Every terminal has a neighbor in \(I\).
* There is a width-at-most-three tree decomposition with a bag containing \(P\).

**Boundary theorem.** In the absence of a forbidden cycle, \(P\) has exactly three vertices, and the graph with its terminal set is one of the 18 types below. In particular, \(|I|\le 15\). All types occur, including one with \(|I|=15\).

The main theorem follows by taking one connected component, with \(P=\varnothing\). Intersecting every bag with the component gives the required decomposition. The conclusion \(|P|=3\) is then impossible.

## 2. The list

Use these three elementary graphs.

* \(S\) is a star with three terminal leaves.
* \(T\) consists of a triangle on \(u,v,h\) and one pendant leaf at each of \(u,v\). The terminals are \(h\) and the two leaves.
* \(U\) consists of a triangle and one terminal leaf at each of its three vertices.

Use the following three larger graphs. The terminals specified initially all have degree two.

* \(X\) has a triangle \(t_1t_2t_3\), a hub \(s\) and terminals \(p_i\), with edges \(p_it_i,p_is\) for \(i=1,2,3\).
* \(Y\) has two triangles \(AA'q\) and \(BB'r\), and edges \(pA,pB,A'B'\). The terminals are \(p,q,r\). Call \(q,r\) the two tips.
* \(Z\) has two vertex-disjoint copies of \(Y\), indexed by 1 and 2. Add the edge \(q_1q_2\) and the two-edge path \(r_1 z r_2\) through a new vertex. The terminals are \(p_1,p_2,z\).

*Historical note.* The 7-vertex graph \(Y\) and 15-vertex graph \(Z\) are isomorphic to the gadgets \(H_7\) and \(H_{15}\) introduced by Exoo (`arXiv:1403.5636`); Garcia (`arXiv:2609.04686`, §3) also tabulates their unrestricted terminal path spectra. What is new here is the terminal-avoidance column of Section 3 (needed whenever two branches share all three terminals), the exhaustive closure classification of all 18 boundary types under treewidth at most three (including unique terminal-preserving isomorphism classification, formally verified in Lean 4 in [the kernel suite](../lean4/kernel/)), and the resulting sharp 60-vertex width-three assembly below.

For \(X,Y,Z\) we can **extend** any subset of the three terminals. At each selected terminal attach a single new leaf, making the old terminal interior and the new leaf a terminal in its place. No terminal is extended twice. The sole excluded choice is the unextended \(X\), whose interior is disconnected. We will use that graph temporarily as a union of two pieces.

| Graph | Extension choices up to symmetry | Number of types | Interior size |
|---|---|---:|---:|
| \(S,T,U\) | None | 3 | 1, 2, 3 |
| \(X\) | Extend 1, 2 or 3 terminals | 3 | 5–7 |
| \(Y\) | Extend 0, 1 or 2 tips, and independently extend \(p\) or leave it | 6 | 4–7 |
| \(Z\) | Extend 0, 1 or 2 of \(p_1,p_2\), and independently extend \(z\) or leave it | 6 | 12–15 |

These counts distinguish graphs up to isomorphisms preserving the terminal set, without individual terminal labels. Indeed, the number of vertices separates the elementary types and \(Z\) from the other groups. \(X\) has one triangle and \(Y\) has two. Removing the terminal leaves of an extended graph recovers its original graph, with the neighbors of the removed leaves marked. In \(X\) any permutation of the terminals is available. Among the terminals of \(Y\), precisely the tips lie on triangles, and the two tips can be exchanged. In \(Z\) the distance between \(p_1,p_2\) is five and each is at distance three from \(z\), as shown below, and swapping the copies exchanges \(p_1,p_2\).

## 3. Paths that forbid gluing

For a pair of terminals of a graph with three terminals, say that a path **avoids the third** if the other terminal is absent from the path. The following are guaranteed sets of lengths. An interval denotes all its integer points. For \(X,Y,Z\), \(t\) is the number of extended endpoints of the pair, so \(0\le t\le2\).

| Pair | Lengths | Lengths avoiding the third |
|---|---|---|
| \(S\), any | 2 | 2 |
| \(T\), containing \(h\) | 2, 3 | 2, 3 |
| \(T\), the leaves | 3, 4 | 3 |
| \(U\), any | 3, 4 | 3, 4 |
| \(X\), any | \([2+t,6+t]\) | \([2+t,4+t]\) |
| \(Y\), containing \(p\) | \([2+t,6+t]\) | \([2+t,5+t]\) |
| \(Y\), the tips | \([3+t,6+t]\) | \([3+t,5+t]\) |
| \(Z\), any | \([7,14]\) | \([7,13]\) |

Here is a direct verification.

1. In \(S\) take the path through its center. In \(T\) or \(U\), between the two relevant triangle vertices one may use their edge or go around the third triangle vertex. In \(T\), that detour between the two leaves uses \(h\).
2. In \(X\), connect \(p_i,p_j\) through \(s\), or through the triangle using one or two triangle edges. For lengths 5 and 6 go from \(p_i\) to \(s\), then to the remaining \(p_k\), then through \(t_k\) to \(t_j\) by one or two triangle edges and on to \(p_j\).
3. In \(Y\) the paths \(pAq,\ pAA'q,\ pBB'A'q,\ pBB'A'Aq,\ pBrB'A'Aq\) have lengths 2 through 6 in order. Only the last uses \(r\). Exchange the two triangles for \(p,r\). From \(q\) to \(r\) via \(A'B'\), detouring independently through \(A\) and \(B\) gives 3 through 5 avoiding \(p\). The path \(qA'ApBB'r\) has length 6.
4. In \(Z\), from \(p_1\) to \(p_2\) through \(q_1q_2\) we get \([2,6]+1+[2,6]=[5,13]\) avoiding \(z\). Via \(r_1zr_2\) we get \([6,14]\). From \(p_1\) to \(z\) within the first copy and then via \(r_1z\) we get \([3,7]\). Via \(q_1q_2\) and then \(r_2z\) we get \([2,6]+1+[3,6]+1=[7,14]\), with \([7,13]\) available avoiding \(p_2\). The same holds with the copies exchanged. These sums fill their intervals since one may increase each summand one unit at a time from its minimum to its maximum. Every concatenation here is simple because the two copies are disjoint. For the distance assertions in Section 2, each \(p_i\) is at distance at least two from either tip in its copy. A path between the two \(p_i\) must cross between the copies, and a path to \(z\) must end via a tip. The exhibited paths attain the resulting lower bounds.
5. An extension at either endpoint adds one to all displayed paths. Extending the third terminal preserves any avoidance guarantee. For \(Z\) the unextended intervals include \([5,14]\) and \([5,13]\) respectively, so the shorter displayed intervals hold after any shift by \(t\).

Two facts will be used repeatedly. First, a direct edge between terminals of \(T,U,X,Y,Z\), including the allowed extensions, is impossible. In every case there is a path of length 3 or 7, so the extra edge makes a forbidden cycle. Second, if two pieces have exactly two common vertices, paths between those vertices in the respective pieces give a simple cycle of the sum of their lengths. When they have three common vertices, the same reasoning applies if at least one path avoids the third common vertex. In both situations the paths have disjoint interiors and have length at least two.

## 4. Producing the pieces

Root the decomposition at a bag containing \(P\). For each vertex take the node of least depth among the bags containing it. It is unique because the path between two different least-depth nodes would have a node of smaller depth in their connected subtree. Process the vertices of \(I\) in nonincreasing order of this depth, breaking ties arbitrarily. Leave \(P\) unprocessed.

After each step consider each connected component \(C\) of the subgraph on the processed vertices. Record all edges incident with \(C\), and include as its boundary all vertices outside \(C\) on those edges. In particular the recorded graph contains no edges between boundary vertices. All boundary vertices are unprocessed. We prove by induction that every such recorded graph belongs to the list, with its boundary as the terminal set.

When processing \(x\), the new component consists of \(x\) and exactly the preceding components with a neighbor of \(x\). Call these components' recorded graphs the children. Unchanged components need no further work. Write \(D\) for the new boundary.

**Why \(|D|\le3\).** The union of the occurrence subtrees of all vertices of the new component is connected, because for each edge in the component the endpoint subtrees meet. The topmost node of this union is the topmost node for \(x\), by the processing order. Denote its bag by \(B\). Any \(w\in D\) occurs in this union at a bag witnessing its edge into the component. Its own topmost node has depth at most that of \(B\), including when \(w\in P\). Both topmost nodes are ancestors of the witnessing node, so the connected subtree for \(w\) contains the node of \(B\). Hence \(D\cup\{x\}\subseteq B\), proving the bound.

Each child has, by induction, a triple of terminals consisting of \(x\) and two members of \(D\). Call this triple its support. Different children have disjoint interiors, and their only common vertices are the intersections of their supports. To form the new recorded graph take the union of the children and add \(x\) and its actual edges to \(D\). This accounts for every edge, since different preceding components have no edges between them. The degree of \(x\) in the result must be at least three. These are all the conditions used below.

## 5. Equal supports and groups of children

**Equal supports.** The only pair allowed on the same triple is \(S,U\). Their union is precisely the unextended \(X\).

To verify this for elementary pieces, two stars give \(2+2\). A star and \(T\) give \(2+2\) using a pair containing \(h\). Two copies of \(T\) admit a pair containing both special terminals \(h\), or any pair through the common special terminal if they coincide. Again this gives \(2+2\). For \(T,U\) use the two leaves of \(T\) for \(4+4\), with \(U\)'s path avoiding the third. For two copies of \(U\) use any pair for \(4+4\).

Call \(X,Y,Z\) and their allowed extensions large pieces, also allowing the temporary unextended \(X\). A star and a large piece yield \(2+6\) for \(X,Y\) and \(2+14\) for \(Z\). A \(T\) or \(U\) with a large piece yields \(3+5\) for \(X,Y\) and \(3+13\) for \(Z\). The elementary path in each case can avoid the third. In \(X,Y\) every pair admits length 4 avoiding the third, except possibly the two tips of \(Y\) when both are extended. For two such pieces choose a pair exceptional in neither, which is possible among three pairs, and use \(4+4\). For \(Z\) with \(X,Y\) use \(12+4\) on a nonexceptional pair. Two copies of \(Z\) give \(8+8\) avoiding the third. This proves the claim. Replace any \(S,U\) pair on one support by \(X\) for the rest of the step. No further child on that support is possible.

**Distinct supports.** There are at most three different supports, since each contains \(x\) and two of at most three other vertices. Any two distinct ones meet in exactly two vertices. Thus paths here can use the third terminal of their own piece.

A large piece and an elementary piece are impossible by the same sums as above. Two large pieces involving \(Z\) are impossible using \(8+8\) for two copies of \(Z\), or \(11+5\) for \(Z\) with \(X,Y\).

For two pieces of types \(X,Y\), the shared pair allows \(4+4\) unless it consists of two extended tips in one \(Y\). That side has the interval \([5,8]\). If the other interval contains 3 or 8 we obtain \(5+3\) or \(8+8\). The only interval left in the table is \([4,7]\), from the tips of another \(Y\) with exactly one extended. In particular **both pieces must share their two tips**. Three distinct supports with large pieces are impossible, because any one piece would have to use two different pairs as its unique pair of tips.

For elementary pieces classify a pair as strong when it has length 2 in the table, and weak otherwise. Weak pairs have length 4. Each pair of children must have opposite classifications on the shared pair, since otherwise \(2+2\) or \(4+4\) is forbidden. If there were three children, write their supports as \(xab,xbc,xca\). For each child look at its two pairs containing \(x\). The possibilities are two strong pairs (\(S\) or \(T\) with \(h=x\)), one of each (\(T\) with \(h\ne x\)), or two weak pairs (\(U\)). The total number of strong occurrences must be three, one for each of \(xa,xb,xc\).

* If all three children have one of each, each supplies a path of length 2 or 3 on its pair **excluding** \(x\), avoiding \(x\). Choose lengths \(2,3,3\).
* Otherwise the three counts are \(2,1,0\). On its pair excluding \(x\), avoiding \(x\), the first child supplies length 2 for \(S\) or 3 for \(T\). The second supplies 3 or 2 respectively, and \(U\) supplies 3.

In either case the paths join around \(abc\) to a simple 8-cycle, as they avoid \(x\) and their interiors are disjoint. This proves that at most two pieces remain after the equal-support replacement.

## 6. Finishing the induction

* **No child.** There must be three neighbors of \(x\) in \(D\), giving \(S\).
* **One child.** Its support is \(xab\), with at most one additional possible neighbor \(c\) in \(D\). In \(S\), joining \(x\) to both \(a,b\) makes a 4-cycle through the star center. Hence \(x\) must join exactly one of \(a,b\) and also \(c\), giving \(T\). In every other type the two edges \(xa,xb\) are forbidden by Section 3. The only way to reach degree three is for \(x\) to have degree two already and join \(c\). In \(T\) this requires \(x=h\) and yields \(U\). In \(U\) it is impossible. In a large piece it is exactly the extension of an unextended terminal. This includes the first extension of a temporary \(X\).
* **Two elementary pieces.** Write their supports as \(xab,xac\), strong and weak respectively on \(xa\). The weak piece is \(T\) with \(h=c\), or \(U\). It contributes one edge at \(x\), and neither \(xa\) nor \(xc\) can be added. If the strong piece is \(S\), the edge \(xb\) is necessary. If it is \(T\), the edge \(xb\) is impossible, so \(h=x\) is necessary. Each possibility gives \(Y\), as follows. On the strong side the triangle is formed by \(x,b\) and the star center for \(S\), or it is the triangle through \(x\) in \(T\). On the weak side use its triangle. The edge from \(x\) to the weak triangle gives the direct link between the triangles, and the path through \(a\) gives the two-edge link. On the weak side \(x,a\) are leaves attached to different triangle vertices. On the strong side the two links end at \(x\) and the neighbor of \(a\), which is the star center or a triangle vertex distinct from \(h=x\). The remaining tip is extended on the strong side exactly for \(T\), and on the weak side exactly for \(U\).
* **Two large pieces.** The shared pair \(x,a\) consists of the tips of two copies of \(Y\). Both tips are extended on one side and exactly one on the other. There are no possible new edges at \(x\), because all three other terminals occur with \(x\) in a large piece. Thus \(x\) must be unextended on the second side to contribute two edges there. The other shared terminal \(a\) is extended on both sides. Identifying the terminals at \(x\) therefore gives a direct link between original tips, and identifying them at \(a\) gives a two-edge link with midpoint \(a\). This is \(Z\) with \(z=a\), with possible extensions at \(p_1,p_2\).

In every surviving case the new boundary has exactly three vertices. This proves the induction, and its last step gives the claimed classification since \(I\) is connected.

## 7. Realizability and sharpness

We give explicit width checks. In an elimination step, join all remaining neighbors of the vertex to each other, then delete the vertex. If each step has at most three remaining neighbors and we finish with at most four vertices, there is a decomposition of width at most three with a bag containing the final set. To see this, start with that set as one bag and reverse the steps. Maintain the property that every clique (set of pairwise adjacent vertices) is contained in some bag. At the reversal of a deletion, the neighbor set is a clique by the added edges. Attach a new bag containing the restored vertex and this set to an existing bag containing the set. All edges at the vertex are covered, the occurrence subtrees stay connected, and any clique containing the vertex is inside the new bag. Removing the extra edges from the previous fill operation only reduces the clique requirements. This proves the criterion.

For each listed graph leave its three original terminals until the interior is eliminated.

* For \(S,T,U\) eliminate the center, the two nonterminals, or the three vertices of the triangle respectively. In \(T\) the second nonterminal can have at most the three terminals left. In \(U\) the second has at most the final triangle vertex and the first two leaves as neighbors. The last has at most the three leaves.
* In \(X\) use the order for \(U\), then remove the hub.
* In \(Y\) remove \(A,B,A',B'\). The respective remaining neighbor sets are \(\{p,q,A'\},\{p,r,B'\},\{p,q,B'\},\{p,q,r\}\).
* In \(Z\) first perform the \(Y\) eliminations in both copies. Now each terminal triple is a clique. Eliminate \(q_1,r_1,r_2,q_2\), seeing respectively \(\{p_1,r_1,q_2\},\{p_1,z,q_2\},\{p_2,z,q_2\},\{p_1,p_2,z\}\).

With extensions, carry out the same steps, then remove each extended original terminal, which sees at most the two other current terminals and its own new leaf. The elementary interiors are a vertex, an edge and a triangle respectively. The interior of \(X\) becomes connected with the first extension. In \(Y\) the interior is the path \(AA'B'B\). In \(Z\) the two such paths are joined through \(q_1q_2\), and each \(r_i\) has two neighbors on the corresponding path. Every original interior vertex in these graphs has degree three, and every terminal is adjacent only to interior vertices. Each extension adds an interior vertex adjacent to two old interior vertices and a new leaf, preserving the required degrees and connectivity.

Extensions cannot create a cycle, since the new leaves have degree one. In the elementary pieces the only possible cycle is a triangle. In \(X\) a cycle through the hub has at least five edges because two distinct terminals must be joined through the triangle. In \(Y\) a cycle using both triangles must use both links and at least one triangle edge on each side, also at least five edges. The unextended \(X,Y\) have just seven vertices each. In \(Z\) a cycle meeting both copies of \(Y\) uses both links and a path from tip to tip in each copy. Each such path has length at least three, since the tips are nonadjacent with disjoint neighbor sets. Hence this cycle has length at least nine and at most the order 15 of \(Z\). Thus every listed type avoids all forbidden cycles.

**A connected cubic example needing 16.** Take four disjoint copies of the unextended \(Z\), numbered 0 through 3. Within each pair of copies \((0,1)\) and \((2,3)\) add two matching edges, \(p_1\) to \(p_1\) and \(p_2\) to \(p_2\). Finally link \(z\) to \(z\) for each of the pairs \((1,2)\) and \((3,0)\). This is a connected simple cubic graph of order 60, since each original degree-two terminal receives exactly one new edge.

Eliminate the interior of each copy by the order above. For each matched pair write the remaining triangles as \(a,b,c\) and \(a',b',c'\), in the order \(p_1,p_2,z\). Eliminate \(a,b,a',b'\), seeing \(\{b,c,a'\},\{c,a',b'\},\{b',c,c'\},\{c,c'\}\) respectively. Only the four \(z\) vertices remain. This proves the width bound.

A simple cycle using an external edge at a copy must use exactly two there. Indeed it enters as often as it leaves, and there are only three external edges. Contracting the visited copies for the purpose of tracing this cycle, the cycle thus either uses the two matching edges of a single pair or passes through all four copies. In the former case it has length at least \(2+2\cdot5=12\) by the distance between \(p_1,p_2\). In the latter it has length at least \(4+4\cdot3=16\) by the distances from \(z\). Taking the \(p_1\) matching edge for each pair, both \(z\) links, and length-three paths from \(p_1\) to \(z\) gives a simple 16-cycle. Internal cycles avoid 4 and 8 by the preceding analysis. This proves sharpness.

The accompanying [generator and checker](../computation/sharp3.py) prints the edge list, verifies the elimination order, and checks all powers of two from 4 through 60. Its cycle search uses distinct vertices and requires an edge from the last vertex back to the first. Restricting all vertices after the first to have larger labels is exhaustive because every cycle can be started at its least vertex. The global width-three theorem, the unique 18-type terminal-preserving isomorphism classification, and the degree, connectivity, treewidth upper bound and cycle claims for this 60-vertex graph are also formally verified in Lean 4 ([the kernel suite](../lean4/kernel/)).

## 8. Referee check

The most delicate issue is that two paths with matching endpoints can together repeat a third terminal. The equal-support argument explicitly requires one path to avoid that terminal. The three-child argument requires all three paths to avoid \(x\). In the remaining pair arguments the supports have only two vertices in common, so their paths cannot have another vertex in common. The induction also uses the absence of recorded terminal-terminal edges, which is why the edges to unprocessed neighbors are introduced exactly at the processing step of their first endpoint.

A set of three attachment vertices alone does not ensure the boundary hypothesis. The width-three decomposition must have a bag containing the attachment set. The argument gives no restriction on arbitrary such cuts without that hypothesis, and it leaves the unrestricted conjecture open.
