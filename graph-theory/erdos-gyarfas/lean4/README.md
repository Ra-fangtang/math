# Lean 4 verification

Run the commands below from **this directory**. The shared [Lake configuration](lakefile.toml) has two default targets, `Main` and `EgLean`. The width-three project is independent of the native calculation at width four.

## Toolchain and dependencies

The [toolchain](lean-toolchain) pins Lean `v4.38.0-rc1`. The [manifest](lake-manifest.json) pins Mathlib `59eeb892afd065d2c2235b764388c2ea2f47e00b` and its dependencies. Use Elan, Git, the native build tools for the Lean toolchain, and Python 3.10+ with its standard library. No update of the manifest is needed.

```sh
elan --version
lean --version
lake --version
lake exe cache get
lake --no-build build Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Data.Finset.Sort Mathlib.Data.List.Sort Mathlib.Algebra.Group.Basic Mathlib.Tactic.FinCases Mathlib.Tactic.Tauto
```

The last command checks all direct Mathlib imports without building missing modules. If it reports a missing target, restore the pinned dependencies and cache before continuing. When an exact cache is already in place the fetch can be skipped. Native precompilation is enabled for `EgLeanTw4`, which implements the checker.

## Three reproducible checks

Each block below adds one layer. The last block also works on its own after the dependency check. A nonzero exit from an audit means a check failed.

**1. Original kernel suite.** The [38 source modules](kernel/README.md) are imported by [Main](kernel/Main.lean). This target covers treewidth three, uniqueness up to terminal-preserving isomorphism, both sharpness examples, and the upper bound on abelian lifts.

```sh
lake build Main
python -B audit.py --kernel-only
```

**2. Include width-four soundness without evaluating the table.** The plus sign selects the module. Both targets must be built for this audit.

```sh
lake build Main +EgLean.Bridge
python -B audit.py --with-soundness
```

[EgLean.checkTw4Closure_sound](reflection/EgLean/Treewidth4Sound.lean) quantifies over a table `pieces` and assumes `checkTw4Closure pieces = true`. [erdos_gyarfas_tw4_of_check](reflection/EgLean/Bridge.lean) presents this implication using the same predicates as `Main`. [Data](reflection/EgLeanTw4/Data.lean) and [Cert](reflection/EgLeanTw4/Cert.lean) are imported, but the proof in [Check](reflection/EgLeanTw4/Check.lean) is not imported. The existence of a working concrete table remains a hypothesis at this stage.

**3. Include the concrete reflection proof and the unconditional theorem.**

```sh
lake build
python -B audit.py
```

In a Lean file, `import Main` and `import EgLean` expose both public declarations. Use `lake env lean` to check the file. With the same graph, degree hypothesis and treewidth predicate, the new theorem reads

```lean
theorem erdos_gyarfas_tw4
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (htw : HasTreewidthLe G 4) :
    HasSimpleCycleOfLen G 4 ∨ HasSimpleCycleOfLen G 8 ∨
      HasSimpleCycleOfLen G 16 ∨ HasSimpleCycleOfLen G 32
```

[EgLean.erdos_gyarfas_treewidth_le_four](reflection/EgLean/Treewidth4.lean) retains the original statement with an explicit adjacency decision procedure. [EgLean.lean](reflection/EgLean.lean) uses classical decidability and the [bridge](reflection/EgLean/Bridge.lean) to expose the common API. The two tree decompositions differ in the indexing type for the finite tree. The proof transports the bags and proves equivalence for every width. The equality of the two cycle predicates is definitional. Both use `SimpleGraph.Walk.IsCycle`.

## What the audits enforce

[The audit](audit.py) reads the built modules via Lean's `Lean.Util.CollectAxioms`. It enumerates every local declaration, checks the transitive dependencies, checks locally introduced axioms and runs `#print axioms` for the named results. It also runs the [kernel data checks](kernel/audit.py). Build the sources immediately before auditing to ensure the imported modules are current.

The first two audits allow only `propext`, `Classical.choice` and `Quot.sound`. The full audit allows exactly one additional generated axiom under this toolchain.

```text
EgLean.Tw4.tw4_closure_certified._native.native_decide.ax_1_1
```

Apart from the generated axiom itself, exactly three declarations may depend on it.

* `EgLean.Tw4.tw4_closure_certified`
* `EgLean.erdos_gyarfas_treewidth_le_four`
* `erdos_gyarfas_tw4`

The evaluation in `Check.lean` uses a locally scoped `trustEvalAsAxioms` option and one `native_decide`. Inspect [the audit output](../verification/lean-full.log) to see the dependency table. A change to Lean's generated name also causes this audit to fail and requires review.

For the full audit, Lean emits the parsed sizes, terminal counts and all adjacency lists of the 2,460 pieces. Python compares them with [the serialized catalogue](../computation/types4.json) in the same order and checks the two placement counts, 234,360 and 9,810. The separate C++17 checker enumerates all first labels. Its pair count does not measure Lean's traversal. These comparisons are reproducibility tests outside the theorem.

The primary build uses this directory's Lake manifest. The optional standalone configuration under `kernel/` is retained for users with the historical offline archive. That binary archive is excluded from this distribution.

