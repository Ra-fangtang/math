# Power-of-two cycles at treewidth at most four

**Computer-assisted theorem.** Every nonempty finite simple undirected graph of minimum degree at least three and treewidth at most four has a simple cycle of length 4, 8, 16 or 32. The upper bound of 32 is best possible even for connected cubic graphs. At treewidth at most three the analogous sharp bound is 16.

More locally, let the vertex set of a finite simple graph \(G\) be partitioned into \(I\) and \(P\), where \(I\) is nonempty and induces a connected subgraph. Assume that \(P\) is independent, that each vertex of \(P\) has a neighbor in \(I\), and that every vertex of \(I\) has degree at least three in \(G\). Suppose \(G\) has a tree decomposition of width at most four with a bag containing \(P\). If \(G\) has no simple cycle of length 4, 8, 16 or 32, the pair consisting of the graph and its terminal set has one of the types in [the finite list](../computation/types4.json), up to an isomorphism preserving the terminal set. In particular, it has **three or four terminals**. For three terminals there are 30 types with at most 15 interior vertices. For four terminals there are 2,430 types with at most 30 interior vertices. Both maxima occur.

This local version implies the first assertion by taking any connected component with empty terminal set. Restricting a tree decomposition to a component by intersecting all its bags with the component preserves its width bound and the required occurrence conditions. For a fully noncomputational proof at width three (also formally verified in Lean 4 in [the kernel suite](../lean4/kernel/)) and the sharpness example at that width see [the companion proof](treewidth3.md), especially Section 7 and its [edge-list generator](../computation/sharp3.py).

For comparison, [MathLab, Theorem 3.1](https://hexagonmath.org/pdf/2612.01080v1#page=5) gives a bound of 8 at **pathwidth** three. Its path decomposition is a special case in which the bag tree is a path. The proof below allows branching and does not use that theorem. It does not establish priority.

## 1. From a decomposition to a sequence of connected pieces

A tree decomposition assigns vertex sets called bags to the nodes of a finite tree. Every vertex occurs in some bag, every edge has both ends in some bag, and the nodes containing any fixed vertex form a connected subtree. The width is the largest bag size minus one. Treewidth is the least possible width. For a nonempty connected node set in a rooted tree there is a unique shallowest node and it is an ancestor of every node in the set. Indeed, the path between any two nodes in the set remains in it. Two shallowest nodes, or a shallowest node and another node outside its descendants, would put a strictly shallower common ancestor on such a path.

For the two computations let the forbidden lengths be 4, 8 and 16 at width three, and 4, 8, 16 and 32 at width four. Take a decomposition of width at most \(k\), where \(k=3\) or \(4\), rooted at a bag containing \(P\). For each vertex \(v\) let \(t(v)\) be the shallowest node containing it. Process the vertices in \(I\) by nonincreasing depth of \(t(v)\), breaking ties arbitrarily, leaving \(P\) unprocessed.

At any step, for each connected component \(C\) induced by the processed vertices, record the following **piece**.

* Its interior is \(C\), and its terminals are the neighbors of \(C\) outside \(C\).
* Its edges are exactly the original edges with at least one endpoint in \(C\). In particular, edges with both ends on its boundary are deferred, even if present in the original graph.

When processing \(x\), the newly formed component consists of \(x\) and exactly those previous components with a neighbor at \(x\). The prior pieces of these components are called children. Each child has \(x\) among its terminals. Write \(D\) for the new component's set of terminals.

**Boundary bound.** The union of the occurrence subtrees for vertices of the newly formed component is connected. For each edge of the component the two corresponding subtrees intersect, and paths in the component link all its vertices. The shallowest node of the union is \(t(x)\), since the other vertices were processed earlier. Every \(w\in D\) occurs somewhere in this union, by a bag containing an edge to the component. At such a node, both \(t(w)\) and \(t(x)\) are ancestors. As \(w\) is unprocessed, \(t(w)\) has depth at most that of \(t(x)\). Thus the occurrence subtree for \(w\) includes \(t(x)\). Its bag contains \(D\cup\{x\}\), so \(|D|\le k\).

Every child terminal other than \(x\) remains in \(D\). Distinct child interiors are disjoint, have no edges between them, and are disjoint from all child boundaries. All new edges not recorded in a child join \(x\) to vertices of \(D\), because every other interior vertex already had all its incident edges recorded. This derives the following rule.

## 2. The exhaustive rule

Take \(k+1\) distinct slots \(0,\ldots,k\), with 0 denoting \(x\).

1. Choose any finite multiset of children from the list already obtained. Use a fresh copy each time. For each child choose an injection of its terminals into the slots whose image includes 0. Identify its terminals with their images. Keep its interior disjoint from every other copy and from all slots.
2. Add edges from 0 to any subset of the positive slots. Require degree at least three at 0. Discard any graph containing a simple cycle of any forbidden length. Delete all unused positive slots. The remaining positive slots are the new terminals and 0 is now interior.
3. Retain the result up to isomorphism preserving the set of terminals. Begin with the rule using no children and continue to closure.

No child contains an edge between slots. The construction therefore adds neither loops nor repeated edges. Connectedness of the interior follows because each child is connected internally and has a neighbor at 0. The degrees of old interior vertices are unchanged. Every retained piece has a width-\(k\) decomposition with its terminals in one bag. Indeed make the new bag from 0 and the retained terminals, and attach to it the decomposition of each child at a bag containing that child's terminals. Every occurrence subtree of an identified vertex stays connected through the new bag. All other subtrees are unchanged. The new edges are covered there. The same argument without children supplies the base case.

Conversely, Section 1 proves inductively that every recorded component of a graph satisfying the local hypotheses occurs in any set closed under this rule. All recorded graphs are subgraphs of the original graph and so avoid all forbidden cycles. At the last step the connected interior is \(I\) and its terminals are exactly \(P\). Therefore a finite closed list containing only pieces with three or four terminals proves the theorem, for graphs of **all orders**. No truncation of the input order or the number of children is legitimate or needed.

## 3. How to check closure

The executable part of this proof is [closure.py](../computation/closure.py). The following verifies its enumeration and each reduction of the search.

**Cycle search.** In `through`, start at \(x\) and keep pairs consisting of the last vertex and a bit mask of the vertices used on a simple path. Initially the only path is the single vertex \(x\). A step extends each path by every neighbor of its last vertex whose bit is absent, setting that bit. By induction this lists all simple paths of each considered length and introduces none with repeated vertices.

At depth \(d\) with \(2d\) forbidden, group these paths by their other endpoint \(v\). Remove the bits of \(x,v\) and test whether two masks in one group are disjoint. If so, one path followed by the reverse of the other is a simple \(2d\)-cycle. Their interiors are disjoint and nonempty because \(d\ge2\). Conversely every such cycle through \(x\) splits at its opposite vertex into two such paths. No continuation beyond depth 8 is needed at width three. At width four we may also stop there if fewer than 32 vertices have degree at least two in the current graph, because every vertex on a 32-cycle would have at least two incident edges.

While adding a child to a previously valid union, any new forbidden cycle uses old and new edges, so must pass through an identified slot incident to edges on both sides. We test every such slot. The child by itself has already been checked. When adding edges at 0, every new cycle must contain 0. These facts justify the local tests. A partial union rejected for a witnessed cycle cannot be rescued later, since distinct slots are never identified with one another.

**Path filter.** For an ordered pair of distinct terminals \(u,v\) of a child, `profiles` uses depth-first search extending a simple path by unused neighbors, marking on entry and unmarking on return, to obtain two sets through length 14. One contains lengths of all simple \(u,v\)-paths, the other only lengths attainable while avoiding all other terminals of that child. Reaching any terminal other than the starting vertex turns off the avoidance flag for subsequent extensions, after recording the current endpoint. The filter only tests sums 4, 8 and 16, so a path longer than 14 cannot matter to it. Every terminal-to-terminal path in a child has length at least two. The separate cycle search checks 32 at width four.

For two distinct child copies sharing slots \(s,t\), take any such path on one side and a path avoiding all other terminals on the other. Their interiors are disjoint, since the only common vertices of two copies are shared terminals. If the sum is forbidden, the two paths exhibit a forbidden simple cycle. This is exactly the rejection in `conflicts`, with both sides tried in both roles. The filter need not detect all bad unions. The cycle search checks surviving unions directly.

**Choice of the first child.** Give each new type the next integer index. Process indices in increasing order, including newly appended types until the queue is exhausted. For a nonempty collection of children, designate one of greatest index as first. At its turn every type needed by this collection, including itself, is indexed for use as a companion. In the first child try each terminal as 0. We may map its others to slots \(1,\ldots,b-1\) in order, with \(b\) its terminal count, because a permutation of the positive slots realizes this normalization and acts on the entire construction. Any isomorphism of a child to its saved representative transports the chosen injection along with it.

**Listing companions.** Every other child must contain slot 0. If it shares only that slot with the first child, all its other terminals are injected into the unused slots in every possible order. Otherwise let \(y\) be the least positive shared slot. Try every ordered pair of its terminals for \(0,y\). The index by path sets merely groups these ordered pairs for the path filter. Inject the remaining terminals in every order into distinct positive slots that are either unused by the first child or larger than \(y\). This enumerates exactly the possibilities having that least shared slot, subject to the path filter on shared pairs. The lower bound of three on companion size in the code is justified dynamically. The program stops with an error at the very first output with fewer than three terminals, before it could be used as a child. Initially there are no children.

**Further children.** At each call to `extend`, try finishing the current union and also try every companion that passes the tests. The list for further recursion is the surviving suffix starting **at** the chosen entry, permitting repetitions. A dropped candidate already creates a forbidden simple cycle on a subunion, which persists under any further attachments. Every multiset can be read in nondecreasing order of its entries in the initial companion list. Its partial unions must all survive if its completed union is valid. No maximum depth is supplied to the recursion. Successful termination, including the empty queue at the end, is part of the computation.

**Finishing a union.** Test edges to occupied positive slots individually, removing each after the test. An edge producing a cycle on its own cannot be in any valid extension. Test every subset of the other occupied slots. For unused slots only the number selected matters by permutation symmetry. These slots become leaves, so cannot belong to a new cycle. When two or more previously occupied slots are selected the code checks for cycles from the combination as well. Old vertices retain their degrees and only 0 needs a new degree check.

**Isomorphism.** The key in `canonical` is a complete adjacency matrix in bit form together with a boundary indicator at each vertex. Equality therefore certifies an actual isomorphism preserving the terminal set. For the count of distinct types, start with the two colors for interior and terminals. Repeatedly refine a color by the sorted multiset of neighboring colors, keeping the old color as part of the key. Sorting the distinct keys gives names independent of vertex labels. A refinement cannot merge classes. At a stable partition with a nonsingleton class, select the least such class by size and color and try every member as the next singleton, with a new color. This strictly increases the class count. Take the lexicographically least resulting code. An isomorphism maps the branches bijectively to corresponding branches, so isomorphic pieces have identical codes. The full code is used for comparison, not a fixed-size hash.


## 4. Finite computation and reproducibility

The following are results of exhaustive evaluation. No input table of pieces or external solver is used to generate the list. The input to the generator is the width alone.

| Width | Terminal count | Number of types | Maximum interior order |
|---:|---:|---:|---:|
| 3 | 3 | 18 | 15 |
| 4 | 3 | 30 | 15 |
| 4 | 4 | 2,430 | 30 |

As a check on the enumeration, the numbers of calls to `finish` by number of children are below. These are calls before the choices of new edges, with repetitions from symmetry. The columns extend as far as the recursion reached.

| Width | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 54 | 122 | 0 | 0 |
| 4 | 1 | 9,810 | 34,160 | 4,576 | 648 |

The run terminated without encountering a piece of boundary size less than three. In particular no output has empty boundary. Sections 1–3 now prove the theorem.

Run the following in [the computation directory](../computation/) with standard Python 3.10 or newer. The first two commands reproduce the counts. To regenerate the JSON files add `--dump` with a fresh filename. The third command independently checks the stored objects. The fourth prints the width-four sharpness graph, with verification results on standard error.

```text
python closure.py 3
python closure.py 4 --verbose
python audit.py
python sharp4.py
python replay.py
```

An entry in [types4.json](../computation/types4.json) or [types3.json](../computation/types3.json) has order `n`, boundary size `b`, and unordered edges listed once. Terminals have labels 0 through \(b-1\). In the width-four file, zero-based entry 1947 attains the three-terminal maximum, and entries 2397–2399 attain the four-terminal maximum.

The [audit](../computation/audit.py) checks every entry for simplicity, boundary incidence, interior degrees and connectivity, and absence of 4-, 8- and 16-cycles. For width four every saved piece has at most 30 vertices of degree at least two, which also excludes a 32-cycle. The audit checks the decomposition directly by eliminating interior vertices in descending label order, adding all edges among remaining neighbors before each deletion. At most \(k\) neighbors remain at any step. For completeness, reverse this order starting with all terminals in one bag. Inductively every clique of the current filled graph is in some bag. The neighbors left at a deletion form a clique after filling. Attach the bag of the restored vertex and those neighbors to a bag containing that clique. This preserves the connected occurrence sets and covers every clique involving the restored vertex. Undoing fill edges can only remove clique requirements. Thus the order certifies the stated width with the terminal bag. The same argument works for elimination of an entire graph starting from an empty bag.

The optional `--workspace` mode requires the historical external module `verify_erdos_gyarfas` and is omitted from the release checks. The component checks certify membership, while the closure computation certifies exhaustiveness.

### Second and clean-room C++17 enumerations of placements

The fifth command runs [replay.py](../computation/replay.py) on the saved lists. At width four it explicitly enumerates every injection into slots 0 through 4 containing slot 0. A three-terminal child has \(3\cdot4\cdot3=36\) such injections, and a four-terminal child has \(4\cdot4\cdot3\cdot2=96\). This gives \(30\cdot36+2430\cdot96=234360\) labeled placements. At width three the analogous count is \(18\cdot3\cdot3\cdot2=324\).

This traversal starts with a child of **least** type index in the fixed list, normalizing its positive slots in increasing order. All placements of its own or a higher type are possible partners. For every pair of slots the checker uses bit sets to record which placements have each path length and which can realize it avoiding other terminals. It removes placements incompatible by the path filter in Section 3. It tries the remaining indices in nonincreasing order, including the selected index itself for the next step, and checks for newly created cycles after each attachment. This covers arbitrary finite multisets by sorting their placement indices after the first child. It tries all subsets of the occupied positive slots for edges to 0, then all counts of fresh leaves. For every legal result it checks the complete canonical code against the saved set. It also checks that no two entries have the same code.

The replay terminated successfully for both lists. At width four it called its finishing routine 1, 9,810, 43,700, 4,168 and 648 times for 0 through 4 children respectively. At width three the counts were 1, 54 and 122. The counts with multiple children can differ from those of the generator because the choice of which child to normalize changes the multiplicity with which isomorphic unions are visited.

Because `closure.py` and `replay.py` share their path-profile, half-path and canonical-code functions, an independent clean-room C++17 verifier ([verifier.cpp](../referee/verifier.cpp)) with zero shared code was subsequently run across all \(27,462,421,980\) unordered pairs of labeled placements without first-child slot normalization. Every one of the \(497,813\) legal outputs matched one of the \(2,460\) stored types by explicit isomorphism, all \(2,460\) types occurred, and zero missing types were found (see [referee/REPORT.md](../referee/REPORT.md), §5).

### Lean 4 verification of the global theorem

For arbitrary candidate data, [the soundness theorem](../lean4/reflection/EgLean/Treewidth4Sound.lean) proves the global cycle bound from a successful check. [The bridge](../lean4/reflection/EgLean/Bridge.lean) transfers it to the definitions of the width-three suite. Both proofs use only standard axioms. A [single compiled evaluation](../lean4/reflection/EgLeanTw4/Check.lean) of the check on the concrete list supplies the additional trust dependency of [`erdos_gyarfas_tw4`](../lean4/reflection/EgLean.lean). The Lean checker normalizes the first placement. The counts in the preceding paragraph come from the independent C++ traversal. The local catalogue sizes and the cut consequences below use the separate enumeration and proofs in this note. See [the audit instructions](../lean4/README.md).

## 5. A connected cubic sharpness example

The [self-contained generator](../computation/sharp4.py) specifies a graph \(F\) of order 61 by listing at each vertex its neighbors of larger label. Its three ports \(0,1,3\) have degree two, and the other vertices have degree three. Make a second copy by adding 61 to each label. Add the three edges joining corresponding ports. See [the resulting edge list](../computation/sharp4.edges). The two copies are disjoint and the new edges form a matching. Thus the graph is simple and cubic. Its 122 vertices give 183 edges.

The generator verifies connectivity by starting from vertex 0 and appending every unseen neighbor until no more can be appended. A missing reachable vertex would give a first missing vertex on a path, whose predecessor would already have appended it. The descending order from 121 to 0 has filled width four, checked by the elimination procedure in Section 4.

The port distances in \(F\) are 8, 11 and 8 for the pairs \((0,1),(0,3),(1,3)\), respectively. The queue in the script visits vertices by increasing distance, since every visited vertex at distance \(j\) adds its unseen neighbors at distance \(j+1\) behind all remaining distance-\(j\) vertices. A shorter path would already have caused discovery from an earlier layer. A cycle traversing the matching uses exactly two of its edges, because it changes sides an even positive number of times and uses no edge twice. Such a cycle has length at least \(8+8+2=18\). The full graph was also exhaustively checked for 4-, 8- and 16-cycles, including cycles within each copy. The search extends paths using unused vertices larger than the first and tests the closing edge at the requested length. This covers every cycle by starting it at its smallest label.

For a 32-cycle take the path

\[
 0,16,15,19,18,14,4,57,56,48,54,50,51,52,49,1
\]

in the first copy, cross at 1, take the reversed translated path, and cross back at 0. The copies are disjoint and the 16 displayed vertices are distinct. A second path in the script gives a 64-cycle in exactly the same way. The script verifies all edges, the lengths and vertex distinctness of both witnesses. Together these tests cover every power of two from 4 through 122. The graph has treewidth exactly four, since the width-three theorem would force a shorter dyadic cycle. This proves sharpness.

## 6. Consequences for sparse cuts

Let \(G\) have minimum degree at least three and no 4-, 8-, 16- or 32-cycle. For any nonempty connected vertex set \(I\) let \(P=N_G(I)\setminus I\). On \(I\cup P\) keep just the edges incident to \(I\). This preserves all degrees in \(I\). If \(|P|\le2\), this graph **cannot** have a width-four decomposition putting \(P\) in one bag. In particular, when \(|P|=2\), completing the pair to an edge gives a graph of treewidth at least five. Otherwise a bag witnessing that edge would still contain both vertices after the added edge was removed. The added edge is never used in a claimed cycle of \(G\). When \(|P|=1\) the bag condition is automatic. Thus if a connected graph satisfying these avoidance conditions has a cut vertex, every component left after deleting it, together with the cut vertex, has treewidth at least five.

The degree defect matters here. For a leaf block meeting the rest only at a vertex \(v\), all other vertices retain their full degree. If the degree of \(v\) within the block is at least three, the block is itself a smaller counterexample whenever the whole graph is a counterexample. If its degree is two, one cannot draw that conclusion. Two disjoint copies of the block identified only at \(v\) would have minimum degree at least three, with degree four at \(v\). Every simple cycle lies in a single copy, since a cycle meeting both copies would need to pass through \(v\) twice before closing, or would leave a disconnected path after deleting \(v\). Hence this operation preserves avoidance. The argument does not assume that a minimal counterexample must be two-connected.

For three or four neighbors in a common bag of such a decomposition, the respective interior bounds are 15 and 30. Merely knowing the cardinality of a cut of size at least two need not supply a common bag.

## 7. Adversarial audit

The most dangerous omission would be to require the children to be different or to intersect only at 0. The proof needs every multiset with every permitted terminal identification. The index ordering, full injections, least shared slot and inclusive suffix in Section 3 account for these possibilities. A false rejection from summing paths that meet another common terminal would also invalidate the conclusion. One of the two paths must avoid all other terminals in the filter, and the direct cycle test enforces vertex-disjoint interiors.

The width-four conclusion depends on an executable finite enumeration. The saved pieces can be checked separately, but their validity alone cannot prove that the list is closed. The run is reproducible, not a formal proof in a proof assistant. For a wider decomposition the bound on the number of slots increases. No closure claim is made for that larger rule.
