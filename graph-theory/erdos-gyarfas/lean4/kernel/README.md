# Erdős–Gyárfás at treewidth three

This Lean project proves `erdos_gyarfas_tw3` for arbitrary nonempty finite Mathlib simple graphs. Minimum degree at least three and treewidth at most three force a simple cycle of length 4, 8 or 16. The bound 16 is attained by a connected cubic graph on 60 vertices.

The project also verifies the 122-vertex example of treewidth four and the abelian-lift upper bound. It leaves the general conjecture open.

## Build and audit

Use the [shared Lake project](../README.md) one level above this directory. Run `lake build Main` there and then `python -B audit.py --kernel-only`. Neither command imports the reflected width-four calculation.

The standalone `lakefile.toml` and Windows helper here are retained for users who already have the original offline cache. The separate `vendor/mathlib-59eeb892.zip` archive is not distributed. The parent project uses the public Mathlib dependency pinned to the same revision.

## Theorem guide

| Declaration | What Lean checks | Source |
|---|---|---|
| `erdos_gyarfas_tw3` | The requested global statement with Mathlib degree, walks, and simple cycles | [Width3Main.lean](Width3Main.lean) |
| `EG.prefix_bound` | Every prefix allowed by the depth order, including ties, gives the boundary bound for the new component | [Boundary.lean](Boundary.lean) |
| `EG.Record.gluing_reduction` | For arbitrary width and forbidden lengths, a closed family with at least three terminals forces a forbidden cycle | [Boundary.lean](Boundary.lean) |
| `EG.Pieces.section3` | Exact boundary loads, interior sizes, and both path guarantees for all 18 concrete graphs | [PieceBook.lean](PieceBook.lean) |
| `EG.Pieces.concrete` | Each concrete graph satisfies the boundary partition, connected interior, degree and incidence conditions and its profile | [Catalogue.lean](Catalogue.lean) |
| `EG.Pieces.boundary` | The local hypotheses and a root bag containing the terminals force three terminals, at most 15 interior vertices, and a listed profile in the absence of a forbidden cycle | [Catalogue.lean](Catalogue.lean) |
| `EG.Pieces.classification` | A Mathlib graph isomorphism to a standard specimen taking the terminal set onto {0,1,2} and the interior onto its complement | [Classification.lean](Classification.lean) |
| `EG.Pieces.classification_explicit` | The same result with all local hypotheses, both directions of adjacency, and pointwise terminal membership | [Classification.lean](Classification.lean) |
| `EG.Pieces.card_kind` | The catalogue has exactly 18 indices | [Classification.lean](Classification.lean) |
| `EG.Pieces.kind_eq_of_iso` | Two standard specimens related by a terminal-preserving graph isomorphism have identical indices | [IsoUnique.lean](IsoUnique.lean) |
| `EG.Pieces.classification_unique` | Each admissible piece avoiding 4, 8 and 16 has a unique standard type | [IsoUnique.lean](IsoUnique.lean) |
| `sharp3_verified` | Cubic, connected, width at most three, no 4- or 8-cycle, and an explicit 16-cycle | [Sharp3.lean](Sharp3.lean) |
| `sharp4_verified` | Cubic, connected, width at most four and greater than three, no 4-, 8- or 16-cycle, and an explicit 32-cycle | [Sharp4.lean](Sharp4.lean) |
| `EG.Voltage.dumbbell` | A cycle of length a, b, M or 2M for M = a + b + 2d in an abelian lift | [Dumbbell.lean](Dumbbell.lean) |
| `EG.Voltage.theorem_C` | For cycle replacements with L = 2^r and r ≥ 2, the lift has a simple cycle of length L, 4L or 8L | [Abelian.lean](Abelian.lean) |

[Main.lean](Main.lean) imports all the results and prints their axiom dependencies. Each of the 17 reported declarations uses only `propext`, `Classical.choice`, and `Quot.sound`.

## How the proof is organized

[Defs.lean](Defs.lean) defines tree decompositions using a finite Mathlib tree, vertex and edge coverage, and connected induced occurrence sets. A local problem has an explicit disjoint partition whose union is the full vertex set. [Reduction.lean](Reduction.lean) identifies the topmost occurrence of a vertex using the unique simple path to the root. The induction runs backwards, choosing any vertex of minimum depth in the current interior. [Boundary.lean](Boundary.lean) also constructs the recorded graph on the interior and its external neighborhood. Its edges are precisely the ambient edges incident with the interior. The proof preserves interior degrees and lifts simple cycles by an injective graph homomorphism.

[Links.lean](Links.lean) turns lists of distinct interior vertices into simple paths with explicit endpoint checks at closure. [Width3Pieces.lean](Width3Pieces.lean) encodes size, degree and path intervals. The `clean` intervals have no third terminal. The two-interval representation for Z uses the stronger shifted intervals from the proof of Section 3. [Compatibility.lean](Compatibility.lean) rules out incompatible shared supports. [Children.lean](Children.lean) uses the strong/weak parity calculation and three paths avoiding the introduced vertex to exclude three children. [GluePaths.lean](GluePaths.lean), [Single.lean](Single.lean) and [Width3Main.lean](Width3Main.lean) construct the surviving profiles, including the temporary union of S and U.

### Exact isomorphism classification

[IsoEdges.lean](IsoEdges.lean) defines the full recorded edge set as unordered pairs. [IsoShape.lean](IsoShape.lean) keeps the ordered terminal roles, including the distinguished vertex z in Z. [IsoRules.lean](IsoRules.lean) proves the edge identities for every surviving gluing. The induction in [IsoInduction.lean](IsoInduction.lean) keeps this edge information together with the degree and path model for the same ordered terminals. It uses the existing arbitrary-tie reduction and the previous exclusions.

[IsoMap.lean](IsoMap.lean) converts the original specimen adjacency lists to unordered edge sets. The 18 table equalities in that file and [IsoTables.lean](IsoTables.lean) are closed computations checked by the kernel. Each corresponding drawing gives a vertex map from a standard table to the input graph and proves an exact image equality for the edge set. [IsoNormalize.lean](IsoNormalize.lean) handles all choices of ordering and extensions. The unextended X is allowed only during a gluing step.

[Classification.lean](Classification.lean) proves that these maps are onto because every vertex has an incident edge. The exact interior size and the three terminals give equal cardinalities, hence bijectivity. Injectivity then reflects adjacency even when the endpoints in an unordered pair are exchanged. The theorem takes the inverse isomorphism so the input graph is the source. In particular, the required bag containing the terminals and the independence of the terminal set are explicit hypotheses.

[IsoUnique.lean](IsoUnique.lean) distinguishes the 18 kinds by the pair consisting of the interior size and the number of length-five walks that start and end in the terminal set. These walks are counted with a specified starting point and may repeat vertices. The file proves invariance under terminal-preserving isomorphism, verifies the 18 counts, and verifies that the pairs are distinct. The kind is unique. Its witnessing isomorphism can vary by an automorphism.

### Sharpness certificates

[Certificate.lean](Certificate.lean) constructs a genuine tree decomposition from the elimination bags. Every parent is later in the order, the root is fixed, and a vertex in a bag propagates through parent bags to its own elimination position. Each original edge is covered. The 60-vertex order follows Section 7 and the 122-vertex order is descending. Both orders, parent arrays, bags, adjacency lists, connectivity ranks and cycle witnesses are explicit in the two data files.

[PortDistance.lean](PortDistance.lean) proves a short-cycle exclusion from distance labels. With a crossing edge removed, a label changes by at most one on each other edge within the current part. If its endpoints differ by at least k, a simple cycle using that edge needs at least k+1 edges. The proof uses the trail property to exclude traversing the exceptional edge twice. [CheckLabels.lean](CheckLabels.lean) proves soundness of the Boolean checks. The width-three example first separates four copies of Z, then pieces of size at most seven, then parts of size at most three. The width-four example first separates the two 61-vertex halves, then eight 15-vertex pieces and two singletons, then smaller parts. Injective labels bound the number of distinct vertices left for a cycle in each part.

[Lifting.lean](Lifting.lean) proves the prefix-sum formula for lifted paths. [Collision.lean](Collision.lean) handles equal, opposite and distinct nonzero sheet changes separately. [Rings.lean](Rings.lean) rotates simple cycles to the required ports and extracts the complementary arc of length L−2. The upper-bound proof works even with additional base edges. The abelian sharpness construction is in the paper. The [separate reflection project](../README.md) verifies the global width-four bound.

## Reproducibility and trust

* `audit.py` compares both Lean adjacency arrays entry by entry to the local edge lists, checks the original file digests, regenerates the five generated modules in an isolated temporary directory, and checks local imports and source tokens.
* `piece_book.py` and `generate.py` write Lean source to the current directory when run directly. Ordinary builds use the checked-in modules. Run `audit.py` to compare generated output without overwriting those modules.
* The finite certificates are checked by Lean, using `decide +kernel` for closed computations. The generators select candidate data. The mathematical theorems use the certified data through proved implications.
* The [kernel audit](../../verification/lean-kernel.log) lists all module counts and the public theorem reports. The [full audit](../../verification/lean-full.log) covers the additional formalization at width four.
