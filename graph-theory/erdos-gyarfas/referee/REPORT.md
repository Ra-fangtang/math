# Referee report on power-of-two cycles at small treewidth

> **Archive note added for this distribution.** This review predates the combined Lean project. Its paths, commands, source line numbers and archive digest refer to the earlier submission. For the current files and commands see the [release instructions](../README.md). The bundled audit programs now read the sibling computation directory and compare the supplied certificates without overwriting them. A machine-specific scratch path in one transcript has been redacted.

**Recommendation — revise before submission.** I found no counterexample to either global treewidth assertion, the sharp abelian theorem, or the exact expansion interval. The independent width-four closure succeeded. Two sentences need qualification. The local statement needs an explicit vertex partition, and the proposed source of disjoint triangles needs distinct centres. The paper also understates two substantial overlaps with earlier work.

This audit concerns the 16 files in the supplied archive, checked on 18 December 2026. Line numbers below are one-based in the submitted files. Piece numbers, slots and graph vertices are zero-based. The scripts and logs cited here accompany this report. The findings concern mathematical validity and priority evidence. They do not certify acceptance by a journal or a proof assistant.

## 1. What is already in the literature

I searched arXiv, Hexagon, MathOverflow, the Erdős problem record, graph and preprint indexes, and the literature on abelian girth and expanders. Search phrases included the conjecture's names with and without accents, “power-of-two cycles”, “treewidth”, “tree-width”, “partial 3-trees”, “partial 4-trees”, “pathwidth”, “cycle replacements”, “abelian lifts”, “inevitable cycles”, “triangle blow-ups”, “expansion”, the two orders, and Exoo's gadget names. I checked the two requested preprints in the original PDFs.

* [Ducoffe and Dumitru, arXiv:2609.28594](https://arxiv.org/pdf/2609.28594) give cut-vertex restrictions for a minimum counterexample in Theorem 2.3, the cubic-vertex bound in Theorem 3.7, and an equivalence involving a single low-degree vertex in Theorem 4.2. Their Theorem 5.1 establishes the power-of-two conclusion through order 40 in general, 66 for bipartite graphs and 48 for cubic graphs. It does **not** state a 4-or-8 conclusion at those orders. The final paragraph on page 12 points to bounded treewidth as a research direction. It supplies neither a width-three nor a width-four theorem. Their one-defect argument is relevant to the two-copy observation at `treewidth4.md:130`.
* [MathLab, Hexagon 2612.01080v1](https://hexagonmath.org/pdf/2612.01080v1) credits Chengyi Fang as research sponsor. Corollary 2.3 concerns abelian Petersen covers. Theorem 3.1 gives 4 or 8 for **pathwidth** at most three. Its final paragraph flags the problem of branching. A tree decomposition need not be a path. Indeed the verified 60-vertex example separates the conclusions. Theorem 5.1 bounds pathwidth in terms of a density defect under global minimality. Section 6 checks biconnected two-defect graphs through 24 vertices. None gives the local classification here.
* The same [MathLab paper, Corollary 4.2 and Theorem 4.4, pages 7–8](https://hexagonmath.org/pdf/2612.01080v1#page=8) already obtains disjoint triangles under its minimality hypotheses and the exact fixed-cycle interval \([r+t(C),r+2t(C)]\) in the contracted graph. Its all-marked case contains \(2r\). Cite Theorem 4.4 explicitly at `expansion.md:19,76–80`. The new part to defend is finding a cycle with the right transition count for **each prescribed target** from expansion, with the stated quantitative dependence. [Friedman and Krivelevich, Theorems 1 and 3](https://arxiv.org/pdf/1912.11011#page=3) give approximate lengths for vertex expanders and exact lengths for graphs with a stronger large-set adjacency condition, respectively. The latter condition does not follow from the present edge expansion hypothesis. Bipartite expanders already illustrate the obstruction.
* The [Petersen result](https://hexagonmath.org/pdf/2612.01080v1#page=3) and the [subdivided-\(K_4\) cover result](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/) concern particular bases. Neither supplies the arbitrary \(L\)-ring construction or its spectrum. [Kelley and Walker, Proposition 4.4](https://math.unl.edu/faculty/Kelley/Kelley_Walker_ISIT08.pdf#page=4) already use the exact dumbbell word. Their assertion of an inevitable single simple length requires scrutiny. Section 6 below gives a connected counterexample to that literal reading. The barbell contribution to abelian girth also predates this package. See [Friedman, Izsak and Silberman, Remark 2.5 and Lemma 2.6](https://arxiv.org/pdf/1511.03678#page=6).
* Other checks included [the MathOverflow finite-order question and McKay's comment](https://mathoverflow.net/questions/512914/has-it-been-verified-exhaustively-that-every-minimum-degree-3-graph-on-at-most-1), [the cubic bipartite question](https://mathoverflow.net/questions/966/looking-for-cubic-bipartite-graphs-with-girth-at-least-six-and-no-cycles-of-len), [induced-path restrictions](https://arxiv.org/abs/2308.05675), [projective cubic graphs](https://arxiv.org/abs/2610.26403), [odd-order Cayley graphs](https://arxiv.org/abs/2611.05060) and [the index of recent partial results](https://aixiv.online/problems/erdos-64). The title of [Tranquilli's 60-vertex lower bound](https://arxiv.org/abs/2608.02675) concerns a bipartite exclusion through 58. The submitted 60-vertex graph contains 16 triangles. The [record of Duran Ballester's withdrawn claim](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0064/claims/2026_08_19_duran_ballester) does not establish an unrestricted solution.

I found no earlier indexed proof of either sharp width bound, the complete abelian result, or the global interval with these hypotheses. I found no documented copy of either complete example. An index search cannot rule out unindexed files, differently labelled copies, or unpublished results. The main Erdős Problems forum did not load directly in this search. I used the accessible papers, MathOverflow and secondary records for cross-checks. No priority or smallest-order claim is warranted.

## 2. The sharpness gadgets are old

The \(Y\) and \(Z\) of `treewidth3.md:33–35,59–61,130` are Exoo's \(H_7,H_{15}\). Compare [Exoo, Figures 2 and 7](https://arxiv.org/pdf/1403.5636) and [Daniel Garcia, §3, Lemma 3.2 and the displayed spectra](https://arxiv.org/pdf/2609.04686#page=4). In Garcia's notation the map
\[
(u,v,w,a,b,c,d)\longmapsto(p,q,r,A',B',A,B)
\]
takes all nine edges of \(H_7\) to \(Y\). The two-copy definition then gives \(Z\) exactly. The unrestricted terminal spectra, including \([3,14]\) and \([5,14]\) in \(Z\), were already recorded there. The avoidance column, the boundary induction and the two complete assemblies require separate assessment.

I extracted induced copies and verified all adjacencies against those earlier definitions. The maps and remaining edges are in [gadgets.log](gadgets.log), produced by [gadgets.py](gadgets.py).

| File | Exact decomposition after cutting the recorded linking edges |
|---|---|
| `sharp3.edges` | Four \(H_{15}\)'s on a four-cycle with two opposite edges doubled. |
| `sharp4.edges` | Eight \(H_{15}\)'s and singletons 1 and 62. The quotient is two \(K_{2,3}\)'s, with a matching joining their three-vertex parts. |

This gives a short additional check on the 122-vertex graph. Within one 61-vertex side the only quotient cycles are the three squares of \(K_{2,3}\). A simple cycle entering a three-port gadget uses exactly two links there. In the ordering in `gadgets.log` the two-vertex part is \(\{1,3\}\), the opposite part is \(\{0,2,4\}\), and 4 is the singleton. For pairs \(02,04,24\) on that opposite side the respective minimum expanded cycle lengths are \(4+5+3+5+3=20\), \(4+5+3+0+5=17\), and \(4+5+5+0+3=17\). Crossings of the matching between the two halves cost at least 18 in total. The remaining internal cycles have the \(H_{15}\) spectrum. This independently explains the absence of 4, 8 and 16.

I also tried to invalidate the need for these examples using earlier witnesses. The 24-vertex construction described by [Exoo on page 3](https://arxiv.org/pdf/1403.5636#page=3) expands \(K_4\) by three \(H_7\)'s and one triangle. Each \(H_7\) has a cycle through all ports, \(u,c,v,a,b,w,d,u\), and hence a triangle minor rooted at those ports. Contract the six old edges after these reductions. The result is the octahedral graph, of minimum degree four. This argument addresses that particular 24-vertex construction.

For [Exoo's \(G_{78}\) architecture](https://arxiv.org/pdf/1403.5636#page=4), make the same triangle reductions and contract all original skeleton edges, merging the three incident at the unexpanded vertex. [prior_width.py](prior_width.py) exhausts width-four elimination orders on the resulting 16-vertex minor for each possible singleton. For a remaining set, two vertices are adjacent after fill exactly when joined by a path with removed internal vertices. This follows by induction on the deleted vertices, so memoization by remaining set is valid. No order worked for any of the 12 singleton choices, independently of port orientation. Thus these \(G_{78}\) constructions have width at least five. See [prior-width.log](prior-width.log). This does not classify all older cubic graphs.

## 3. Boundary reduction, hand proof and sparse cuts

**Textual gap at `treewidth4.md:5`.** Say explicitly that \(V=I\mathbin{\dot\cup}P\). This is explicit at `treewidth3.md:13` and implicit at `treewidth4.md:15–38`. If unnamed vertices are allowed, \(K_{1,3}\) with \(I\) the centre and \(P=\varnothing\) meets the literal degree, connectivity, terminal and bag tests but violates the local conclusion. The centre has degree three in the graph. Its leaves were never processed. Under the intended partition the example is excluded. The main theorem and the application in §6 use the partition correctly.

**Boundary bound.** At `treewidth3.md:75–83` and `treewidth4.md:13–26`, the union of the occurrence subtrees of a connected processed component is connected, even across a cut vertex. It has a unique shallowest node. All previously processed vertices have tops at least as deep as the new vertex \(x\), so that unique node is \(t(x)\). Equal-depth tops in different branches cannot both be shallowest in a connected union. For each outside neighbour \(w\), \(t(w)\) and \(t(x)\) are ancestors of a common edge bag. They are comparable. Since \(w\) is unprocessed, \(t(w)\) is no deeper and the occurrence path for \(w\) contains \(t(x)\). This proves \(D\cup\{x\}\subseteq B_{t(x)}\). The whole fixed set \(P\) need not lie there at intermediate steps. A terminal in the current boundary does, and at the last step \(D=P\). Disconnected global graphs reduce to one component by bag intersection.

**Gluing.** At `treewidth4.md:30–38` each child has a disjoint processed interior. Two previously distinct components have no edge between their interiors. Every incident edge of an old interior vertex is already present, exactly once. A deferred edge between unprocessed vertices enters when its first endpoint is processed, and then joins 0 to a positive slot. An edge permanently inside \(P\) is excluded by hypothesis. Injectivity, fresh interiors and the absence of slot-slot edges in children preclude loops and duplicate edges. The new interior is connected through 0. Only 0 acquires an interior-degree obligation. A zero-child step gives a three-leaf star at width three, and a three- or four-leaf star at width four. Attaching the child decompositions at their terminal bags to the new bag gives the converse width certificate.

**Width three.** [hand.py](hand.py) starts with no types, uses literal injections, full path search, explicit edge subsets and exact graph bijections. The named graphs and JSON do not seed the search. The comparison reads the JSON only after closure. A second C++ traversal gives the same labelled union and output counts.

* At `treewidth3.md:50–71` the table gives guarantees. I checked all three terminal pairs in \(S,T,U\), all eight labelled masks each for \(X,Y,Z\), including temporary \(X\), and both avoidance modes. The [162-row table](paths.csv) has no missing guarantee and 72 strict supersets. The latter are expected, for instance \(p_1\) to \(p_2\) in unextended \(Z\) already permits length five. The shifts of the two endpoints never destroy the common \([7,14]\) and \([7,13]\) guarantees.
* At `treewidth3.md:87–104` the sole equal-support case is \(S,U\). The temporary \(X\) represents exactly their edges and their still-disjoint interiors. It is never stored as a connected child. Processing a common terminal connects those interiors. Both remaining old slots are blocked for new edges, and the new interior vertex has degree two before adding a fresh leaf. This is precisely the first extension. The \(Y,Y\) exception requires intervals \([4,7]\) and \([5,8]\), which force tip pairs. In the three-support elementary case the three paths avoiding 0 meet only at the three outer slots. The possible strong counts are \(1,1,1\) or \(2,1,0\), and in either case the path lengths can be chosen to sum to eight.
* At `treewidth3.md:108–113` the exact split of the 684 cycle-free pairs is 108 equal \(S,U\), 72 strong/weak \(S,T\), 48 \(T,T\), 216 \(S,U\) on different supports, 144 \(T,U\), and 96 \(Y,Y\). All 7,186 candidate third additions left by the subset search failed. A larger valid multiset would have a valid triple. The 709 legal finishes yield exactly \(1+1+1+3+6+6=18\) boundary types. [hand.log](hand.log) records all transitions and the bijection to `types3.json`.

**Theorem B survives with the bag condition.** At `treewidth4.md:126–132`, keeping edges incident to \(I\) preserves each interior degree. The closed list rules out a common bag for zero, one or two terminals at width four. With two terminals a decomposition after adding the edge supplies that bag even when the added edge is erased. With one, the occurrence axiom supplies a bag. Each component at a cut vertex therefore gives the claimed lower bound. Gluing two degree-two-defect blocks at that vertex gives degree four and creates no mixed simple cycle. The 15 and 30 interior bounds for three and four terminals remain conditional on a common bag. This argument gives no such bound solely from cut cardinality.

## 4. Executable proof and independent replay

I reviewed the rejection paths for **false positives** first. One erroneous deletion could invalidate the induction even if every listed graph were valid.

| Submitted code | Adversarial finding |
|---|---|
| `closure.py:42–58` | Each path adds a fresh vertex. Two equal-endpoint half-paths have nonempty interiors for the tested depths. Disjoint masks after removing the ends give a simple cycle, and cutting at the antipode gives the converse. Depth 9 is reached after checking 16. Fewer than 32 vertices of degree at least two preclude a 32-cycle even in disconnected graphs. Equality is searched. |
| `closure.py:61–93` | The avoidance flag changes after recording the first encountered terminal. Recursive calls do not change a sibling's Boolean. Any path on one side plus a clean path on the other has disjoint interiors. Length 14 suffices for sums through 16 because the other path has at least two edges. The filter makes no assertion about 32. |
| `closure.py:96–151` | Terminal injections preserve old edges and identify only slots. An individually bad edge stays bad in every superset. With zero or one selected occupied slot all remaining new edges are leaves, so the earlier single-edge test suffices. Empty slots are interchangeable. A boundary below three raises before being used or silently omitted. |
| `closure.py:153–187,201–217` | An intersection only at 0 needs \(c-1\) free slots, covered by the inclusive maximum \(c=\lvert\mathrm{free}\rvert+1\). Otherwise the least positive shared slot fixes a unique class. Every unused slot and every larger shared slot is available. The current type is indexed before its companions are generated, including itself. A simultaneous permutation normalizes the greatest-index first child. |
| `closure.py:189–199` | A new mixed cycle switches copies at a newly identified slot already incident to an old edge. Testing only such slots suffices. A bad subunion remains bad since distinct slots are never collapsed. The suffix starts at the selected index, so repeated placements are allowed. |
| `closure.py:18–39` | Refinement includes the old color and cannot merge cells. Individualization uses a fresh color and explores each vertex of an invariant cell. Each discrete code stores every adjacency bit plus the original terminal indicator. Equal codes imply an explicit color-preserving isomorphism. The fresh color cannot erase boundary status in the output. |
| `replay.py:17–120` | The first type is least and the initial mask starts at the first label of that type. The recursion passes the current bit before removing it, preserving repetitions. This second enumeration shares the original path, cycle and isomorphism routines. Its agreement alone would leave a common source of error. |

### Independent algorithm

[verifier.cpp](verifier.cpp) is a standalone C++17 program. It parses the submitted compact JSON directly, checks all graphs, validates descending filled elimination to the terminal bag, and checks isomorphism by a full bijection. Distance and degree signatures only choose candidates. The final comparison checks adjacency in both directions. An accepted output must match an actual entry and all entries must be hit.

The `all` mode enumerates every injection containing slot 0, with no normalization of the positive slots. It chooses a largest labelled placement, then sorts the other choices with repetition. Every multiset has such a representation. For pruning, it sums only paths that stop at the first other terminal on **both** sides. All possible new cycles on remaining unions are tested by ordinary simple-path DFS in the graph after stripping leaves. The inputs are tested globally. A mixed cycle contains a slot, so its least vertex is a slot. The search through 16 is completed before looking for 32. Each candidate edge subset, including every subset of unused slots, is tried literally subject to the degree minimum. No programmed recursion-depth limit is used. Numbers below count search states, not isomorphism classes.

| Width-four traversal | 0 children | 1 | 2 | 3 | 4 | Legal finishes | Distinct |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Greatest type first](replay4-max.txt) | 1 | 9,810 | 34,160 | 4,576 | 648 | 29,158 | 2,460 |
| [Least type first](replay4-min.txt) | 1 | 9,810 | 43,700 | 4,168 | 648 | 33,480 | 2,460 |
| [All labelled placements](replay4-all.txt) | 1 | 234,360 | 652,356 | 50,016 | 3,888 | 497,813 | 2,460 |

The first two union vectors reproduce `treewidth4.md:75–82,100–108`. The different multiplicities come from the first-child convention. In the third run the pair count equals \(234360\cdot234361/2\). Exact output from [replay4-all.txt](replay4-all.txt), lines 26–32 follows.

~~~
candidate_pairs=27462421980 clean_clean_rejected=27459084912 after_filter=3337068
additional_clean_clean_prunes=27321736
union_rejections 8=1855536 16=2989920 32=83268
edge_subset_rejections 4=2767764 8=8129544 16=2453544
unions_by_child_count 0=1 1=234360 2=652356 3=50016 4=3888
degree_eligible=13848665 legal_outputs=497813 distinct_outputs=2460 missing=0
CLOSED
~~~

There were 83,268 union rejection events where only 32 among the forbidden lengths was found, across all arities in this traversal. These are not 83,268 nonisomorphic graphs. [crosscheck.py](crosscheck.py) separately reconstructed the logged unions with rows \(1199,1194\) mapped to \(0123,0423\) and rows \(13,2072\) mapped to \(102,3042\). Vertex order starts with five slots, then the child interiors in order. It validated the 32 distinct witness vertices and all edges, and exhausted paths for 4, 8 and 16 on the 37- and 38-vertex graphs. See [crosscheck.log](crosscheck.log). The maxima really are 15 at row 1947 and 30 at rows 2397–2399.

## 5. Independent sharpness certificates

[sharp.py](sharp.py) reads the submitted edge lists, checks endpoints and uniqueness before inserting edges, and checks connectivity and all degrees. It constructs bags, checks all edges and connected vertex occurrences, and independently certifies the lower bounds. The minimum degree of a graph is a lower bound on its treewidth by taking a private vertex in a leaf bag of a reduced decomposition. Treewidth cannot increase under contracting connected disjoint branch sets, as the occurrence subtrees in each set have connected union.

| File | Order and size | Lower and upper bounds | Short-cycle checks |
|---|---|---|---|
| [sharp3 certificate](sharp3-certificate.json) | 60, 90 | Minimum degree 3, verified width-3 bags | 0 squares, 0 octagons, 214 distinct 16-cycles |
| [sharp4 certificate](sharp4-certificate.json) | 122, 183 | 12 connected branch sets giving minor degrees \(4^{10},5^2\), verified width-4 bags | 0 cycles of lengths 4, 8, 16. Verified 32-cycle |

The counts use the least starting vertex and one orientation. [sharp.log](sharp.log) records two independently obtained cycles. The closing edge is implicit.

~~~
16   0 3 1 8 10 12 13 9 11 7 22 25 23 16 18 15
32   1 49 53 54 50 52 51 33 39 37 38 36 41 35 40 3
     64 101 96 102 97 99 98 100 94 112 113 111 115 114 110 62
~~~

The 61-vertex side has port distances \(8,11,8\), as asserted at `treewidth4.md:116`. The submitted generators reproduced both edge lists, including the separate 32- and 64-cycle checks where relevant. This establishes sharp last dyadic lengths in the stated classes. It does not establish minimum orders.

## 6. Abelian lifts

**The apparent prior-art shortcut fails.** Read literally for simple cycles, the length \(2M\) assertion in [Kelley and Walker, Proposition 4.4](https://math.unl.edu/faculty/Kelley/Kelley_Walker_ISIT08.pdf#page=4) already fails for two squares joined by a path of four edges. Take a connected three-sheet cyclic lift, with voltage 1 on one oriented edge of the first square and zero on all other forward edges. The first square becomes one 12-cycle. Three disjoint paths each lead to a separate square. The only simple lengths are 4 and 12, whereas \(2M=32\). The manuscript correctly handles this via the zero-voltage case. It should make explicit why it uses the published walk and proves its own simplicity statement.

**Collision test, `abelian.md:40–85`.** If either ring voltage vanishes, its lift closes without repeated vertices. If both are nonzero and equal up to sign, orient the second to have voltage \(-u\). The two connector traversals start at different sheets when read in the same direction, even for an element of order two. In the remaining case the successive \(x\)-sheets before closure are \(0,u,u+v,v\). A collision would force \(u=0\), \(v=0\), \(u=v\), or \(u=-v\). The \(y\)-sheets are a translate of the same set. Reading copies forward gives starts \(0,v\) for \(A\), \(t+u,t\) for \(B\), and all four \(x\)-sheets for \(D\). Equal projected interior vertices can occur only on copies of the same path or ring. Adding the same prefix voltage preserves the sheet difference. For the global result the two links and the complementary \(L-2\) arc have length \(L\), also when \(L=4\). Simplicity of \(Q\) makes the two far rings distinct.

**Sharpness, `abelian.md:90–200`.** For fixed \(i\) the shorter members of the transpositions do not end in \(i\), and the longer ones do. A reduced word of length at most \(3L\) can always append its next symbol until its last step. It cannot act trivially on the empty word. The Cayley vertices are group elements, so a cycle would give the identity permutation, which is stronger than fixing some individual word. The truncation creates no short relation. The ring through edge zero has voltage \(\pm1\bmod q\), a unit modulo \(q^m\) even when \(q\) is composite. Repeated reduction and division forces every coefficient to vanish since \(|c_j|<q\). This tests equality to zero, so a general uniqueness theorem for signed radix expansions is unnecessary.

A short projected walk is edge-neutral and has no backtrack, even across its seam. Its support has at most \(3L\) edges and minimum degree two. The used links map injectively into a forest, hence are bridges. A connected support of this kind has one or two complete rings. One is incompatible with neutrality. With two, contraction gives a tree with only the two contracted vertices available as leaves, hence a path. Positive and negative laps balance on each ring. A third pair of laps costs at least \(6L\) before paying for the connector. Each visit has only one direction, so exactly four visits and four whole connector traversals remain. Thus the length is \(4L+4d\), \(1\le d\le L/2\). A two-edge connector is impossible since links form a matching. Every other listed length is realized by a link or an arc and two links. In particular for \(L=4\) only 20 remains through 24. There is no shorter dyadic length than \(8L\) in the constructed examples.

**Executable checks.** At `abelian_check.py:45–74` the branch for \(u=v=-v\) gives the intended orientation. The count is \(7\sum_{m=1}^{11}m^3=30,492\). At lines 77–118 the key includes the entire integer displacement and endpoint, so intersection size two is exact. Translation and the rooted square-tree symmetries allow one root. At lines 144–177 the finite lift has free sheet translation, and the DFS tests a closing edge after exactly \(k-1\) steps.

I ran the submitted program. [abelian_audit.py](abelian_audit.py) also searched the integer model directly, pruning only when the remaining length could not cancel the signed edge counts. It tested non-normalized labels in six noncyclic product groups, checked every edge emitted for the finite 509-sheet example against the voltage data, and verified its 32-cycle. [abelian-audit.log](abelian-audit.log) reports 22,923 product-group assignments and exactly \(\{20\}\) through 24 in the integer model. The separate 509-sheet graph has spectrum \(\{12,13,15\}\) through 16. The text at `abelian.md:218–225` correctly separates these examples.

## 7. Expansion, exact lengths and separators

**Growth and pruning, `expansion.md:29–64`.** If the interval is nonempty, \(t\ge1\), \(\rho\le1\), \(\Delta\le K\), and \(n\ge32\). Growth by \(1+\beta/\Delta\) while a ball occupies at most half the current graph forces a strict majority within \(D/2\) rounds. The empty prefix is admissible. For any witness,
\[
(\alpha-\beta)|U|\le K,\qquad \beta=\alpha/8,\quad K=\alpha n/32,\quad |U|\le n/28 .
\]
The next BFS prefix has at most \(n/28+1<n/2\) vertices. It lies in the root ball and contains the descending shortest paths to the root. The graph on that prefix has diameter at most \(D\).

At the first crossing of half the order, the last deletion takes at most half of what remains. This includes an individual deletion because more than \(n/2\) vertices remained just before it. Thus \(|W|\le3n/4\), and the complement of \(U\cup W\) has size between \(3n/14\) and \(n/2\). Only edges surviving from each pruned set to the final complement are charged. Overlap between \(U\) and \(W\) can only loosen the upper bound. In units of \(\alpha n\) the bounds are
\[
\frac18\left(\frac1{28}+\frac34\right)+\frac3{32}
=\frac{43}{224}<\frac{48}{224}=\frac3{14}.
\]
The three \(K\)'s cover the initial witness slack, the next vertex and the individual deletions. With the crossing ruled out, a missing edge from \(R\) to the remaining graph would make \(W\) a witness for \(R\). This uses \(\beta |B|+\Delta|T|\le\beta|W|+K\), without charging the original witness a second time.

**Closing and stopping, `expansion.md:66–85`.** Choose the shortest extension to \(A'\) in the **old** graph on \(A\). The only old path vertex there is its endpoint. A shortest such extension has no earlier contact with \(A'\). The closing path uses two disjoint vertex sets, each met by the old path only at an endpoint. Either internal return can have length zero. The return edge cannot be an old edge once the path has length two. An extension of \(d\) edges adds exactly \(d\) internal vertices and changes \(F\) by a value in \([d,2d]\). It starts at 1 and reaches at least \(1+t\). The first crossing of \(3q/4\) therefore occurs in time and after at least one step.

A return of \(h\le2D+1\) edges creates exactly \(h+1\) new transitions, including both old endpoints. The previous strict inequality gives
\[
3q/4\le r+a <3q/4+2D+2h+1\le3q/4+6D+3\le q .
\]
There is no endpoint rounding loss when \(q=24D+12\). Inactive vertices cannot be consecutive under the edge condition. The weaker half-active hypothesis suffices because \(2a\ge r\) yields \(r+2a\ge4(r+a)/3\ge q\). The independent one- or two-edge detours give all intervening integers. The range is guaranteed, with no assertion of maximality. Finally \(4(36D+18)/3=2(24D+12)\), sufficient for a power of two.

**Separators, `expansion.md:87–103`.** For disjoint triangles, two edges between the same triangles would supply two different common neighbours of the centres, including when the two edges have opposite orientations. Each triangle has at most \(2+1+1=4\) outgoing incidences to other triangles, counting both orientations. For a disconnected \(J\) take a smallest component. Otherwise \(D\le32\log(m)/\rho+2\) for natural logs. The floor inequality in the paper is conservative by one and is sound. Multiplying its bound by \(32\rho\) gives
\[
\rho^2 m <36864\log m+2912\rho <41232\log m<42000\log m,
\]
using \(\log m\ge\log 2>2/3\). While more than \(2m/3\) vertices remain, replacing the current order by that lower bound and its logarithm by \(\log m\) costs a factor \(3/2\) inside the square root. This gives 63000. A last removal of at most half leaves more than \(m/3\) and at most \(2m/3\). Each final crossing edge is charged when its first endpoint is removed.

**A precise qualification at line 89.** Independence of the high-degree vertices alone cannot ensure that all the indicated triangles are disjoint. Take triangles \(012\) and \(034\), then add \(15,26,37,48\) as edges to four leaves. Only vertex 0 has degree four. The degree-three induced subgraph consists of the two edges \(12,34\). Both have the same degree-four common neighbour. The only cycles are the two triangles. This refutes automatic disjointness under the stated illustrative conditions. It has no bearing on the theorem or the separator for an explicitly disjoint family. Replace the illustrative sentence with “Choose at most one two-vertex component per degree-four common neighbour, and assume that the vertices of degree at least four are independent.” If the intended application uses all the components of a subgraph-minimal counterexample, cite [MathLab, Corollary 4.2](https://hexagonmath.org/pdf/2612.01080v1#page=7) and retain its hypotheses.

**Tests.** The supplied `expansion_check.py:93–155` uses enlarged budgets on small graphs. Its 296 closures and 34 early stops in 168 trials reproduce. Those graphs all have \(t=0\). The independent [expansion-audit.log](expansion-audit.log) records 524,288 threshold cases, 80,092 explicit lifts over all 1,194 half-active patterns for \(3\le r\le10\), 35,937 abstract path closures including zero internal distances, and the shared-centre example. These finite tests supplement the inequalities. They are not a nonvacuous large-expander experiment.

## 8. Reproduction and evidence limits

The archive SHA-256 is `20c913d0c72f06d03f5fb45a471b7269fed32501135af1ef9f218166c8b9807c`. All 16 members matched their working copies byte for byte. I used Python 3.10.11 with assertions enabled and MinGW-w64 GCC 8.1.0. The [submitted-script transcript](original-tests.txt), [full width-four generator output](original-closure4.txt) and [regenerated digest](regeneration.log) are separate from the independent runs. Both generated JSON files were byte-identical to their originals. The SHA-256 for `types4.json` is `bcc2466dcf0e42e7472ef1056a970c7d9f6667e3daab7927ff2f013915225a43`.

Run in PowerShell from the directory containing this report, beside the original `eg_width` directory and archive. The independent checks use the example data and import no package code. The cross-check reads the three replay transcripts. The abelian audit separately launches the submitted edge exporter to compare its output to independently reconstructed edges.

~~~powershell
python -B hand.py
python -B sharp.py
python -B gadgets.py
python -B prior_width.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic verifier.cpp -o check.exe
foreach ($width in 3,4) {
    foreach ($mode in 'max','min','all') {
        .\check.exe $width "..\eg_width\types$width.json" $mode |
            Tee-Object -FilePath "replay$width-$mode.txt"
        if ($LASTEXITCODE -ne 0) { throw 'Closure check failed' }
    }
}
python -B crosscheck.py
python -B abelian_audit.py
python -B expansion_audit.py
~~~

To rerun the submission's own programs and compare fresh temporary dumps with the supplied files, run `python -B -u reproduce.py`. I ran the width-four generator separately with `--verbose` and the other programs with `reproduce.py --skip4`. The independent tests share the mathematical rule, graph data and forbidden lengths with the submission. They use separate implementations. There is no claim of formal verification, of checking every possible implementation defect, or of proving bibliographic novelty from search absence.

## 9. Verdicts

The two minor verdicts refer to the local statement and the proposed application. Both corresponding main theorems survived. Theorem B is covered in §3 and by the width-four row.

| Result | Verdict | Exact evidence | Residual risk or one required correction |
|---|---|---|---|
| tw ≤ 3 | SURVIVED FULL ADVERSARIAL AUDIT | `treewidth3.md:50–71,87–113`. `hand.log:1–7` gives 162 checks, 0 failures, 18 types, 709 finishes. `sharp.log:3` gives exact width 3. | No unresolved mathematical step found. Credit the prior \(H_7,H_{15}\) gadgets before claiming novelty. |
| tw ≤ 4, including B | MINOR FIXABLE GAP | `treewidth4.md:5,38,128`. The centre-only interpretation of \(K_{1,3}\) defeats the unpartitioned local reading. `replay4-all.txt:26–32` gives `legal_outputs=497813 distinct_outputs=2460 missing=0`. | Write \(V=I\mathbin{\dot\cup}P\) explicitly. The global proof and sparse-cut application already use that partition. |
| Abelian | SURVIVED FULL ADVERSARIAL AUDIT | `abelian.md:54–85,90–200`. `abelian-audit.log:1–3` gives 22,923 noncyclic assignments, square-tree spectrum \(\{20\}\), and the separate verified 32-cycle. | No unresolved mathematical step found. Make explicit the difference between the old closed walk and a simple lifted cycle. |
| Expansion | MINOR FIXABLE GAP | `expansion.md:50–85,89–103`. `expansion-audit.log:1–6` verifies the constants and exhibits the two triangles sharing vertex 0. | Require distinct centres in the motivating construction or invoke the relevant minimality hypotheses. The interval and the separator for disjoint families stand. |
