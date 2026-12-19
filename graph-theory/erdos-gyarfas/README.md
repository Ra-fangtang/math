# Sharp power-of-two cycle bounds at treewidth at most four

[← All problems / 数学问题索引](../../README.md)

**[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Markdown overview](paper/PAPER.md) · [Lean instructions](lean4/README.md) · [Verification record](verification/README.md)**

Let $G$ be a nonempty finite simple undirected graph of minimum degree at least three. Under each treewidth bound in the table, $G$ has a simple cycle of **at least one** of the indicated lengths. Both final lengths are necessary, even for connected cubic graphs. The unrestricted Erdős–Gyárfás conjecture remains open.

| Treewidth | At least one cycle length | Lean 4 theorem | Sharp example |
| --- | --- | --- | --- |
| At most 3 | 4, 8, 16 | [`erdos_gyarfas_tw3`](lean4/kernel/Width3Main.lean), standard axioms only | [60 vertices](computation/sharp3.edges), shortest power-of-two cycle 16 |
| At most 4 | 4, 8, 16, 32 | [`erdos_gyarfas_tw4`](lean4/reflection/EgLean.lean), reflection with one native evaluation | [122 vertices](computation/sharp4.edges), shortest power-of-two cycle 32 |

The two theorems use the same predicates on Mathlib graphs. The [bridge](lean4/reflection/EgLean/Bridge.lean) proves that the two original formulations of treewidth are equivalent for every width and that the cycle predicates agree by definition. The common interface requires no supplied elimination order or connectivity hypothesis.

## What the formal proofs cover

* The [kernel suite](lean4/kernel/README.md) proves the width-three bound, classifies every admissible width-three piece up to terminal-preserving isomorphism with a unique one of 18 types, verifies both sharpness graphs and proves the abelian-lift upper bound. It uses only `propext`, `Classical.choice` and `Quot.sound`. For the 60-vertex example, the matching lower bound on treewidth follows from the degree argument in Proposition 3.5.
* The [soundness theorem](lean4/reflection/EgLean/Treewidth4Sound.lean) derives the global width-four conclusion from a successful check of **any** candidate table. It and the bridge can be built with the same three standard axioms.
* The [concrete check](lean4/reflection/EgLeanTw4/Check.lean) uses one `native_decide`. The unconditional width-four result therefore also trusts Lean's compiler and native execution. The [full audit](verification/lean-full.log) identifies every declaration depending on that computation.
* The local width-four catalogue, its size bounds and the cut consequences use the [finite enumeration and mathematical argument](paper/treewidth4.md). The Lean theorem at width four states the **global** cycle bound. The abelian sharpness construction and the expansion theorem are proved in the paper.

## Reproduce the results

From the repository root, enter this problem's directory. The paths below are relative to it.

```sh
cd graph-theory/erdos-gyarfas
```

With the pinned Lean toolchain available, work from `lean4/`. Obtain precompiled Mathlib files before running Lake builds. See [the build guide](lean4/README.md) for a dependency check and the separate soundness target.

```sh
cd lean4
lake exe cache get
lake build Main
python -B audit.py --kernel-only
lake build
python -B audit.py
```

The main audit also compares the parsed Lean table with [types4.json](computation/types4.json) in order, including all adjacency lists. No Python program or C++ executable supplies a proof to Lean.

Run the independent checks below from `graph-theory/erdos-gyarfas/`. If you are still in `lean4/`, run `cd ..` first. Use Python 3.10 or newer with assertions enabled. The Python replay regenerates both catalogues and checks that their bytes match the distribution. The C++17 full traversal covers all unordered pairs of labelled placements with repetition. A full run takes considerably longer than a file integrity check.

```sh
python -B verify.py
python -B referee/reproduce.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic referee/verifier.cpp -o referee/check
./referee/check 3 computation/types3.json all
./referee/check 4 computation/types4.json all
```

On Windows, use `referee/check.exe` for the executable. See [computation instructions](computation/README.md) and the [verification record](verification/README.md) for the remaining tests. The [archived referee report](referee/REPORT.md) describes an earlier submission. Its historical paths and archive digest refer to that submission.

## Reading guide

* [Width three](paper/treewidth3.md) gives the hand proof, including terminal avoidance, gluing and sharpness.
* [Width four](paper/treewidth4.md) describes the local boundary theorem, the exhaustive rule and the two-half sharpness graph.
* [Abelian lifts](paper/abelian.md) and [triangle replacements](paper/expansion.md) give the two additional results.
* [SHA256SUMS.txt](SHA256SUMS.txt) covers every distributed file except the manifest itself. The nested [referee manifest](referee/SHA256SUMS.txt) covers its own directory. This directory contains source, data, the paper and verification logs. Mathlib caches and local build products are excluded.

