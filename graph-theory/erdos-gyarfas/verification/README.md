# Verification record

The checks below were run on 19 December 2026 on Windows x86-64 in a separate build directory. The release files were checked against the files used in that directory. The [project manifest](../SHA256SUMS.txt) records the distributed bytes.

## Lean 4

Elan 4.5.0, Lean 4.38.0-rc1 (commit `4b0b4e960f459d46bcc702df65fcda065cba602f`), Lake 5.0.0-src+4b0b4e9, Mathlib `59eeb892afd065d2c2235b764388c2ea2f47e00b`. The toolchain was checked before compilation. The build reused precompiled dependencies. [The no-build dependency check](dependencies.log) found all direct imports ready. Downloading the public cache on a new machine was not tested.

Only local project outputs were cleaned before the following three builds. The [staging checks](independence.log) verified that `EgLeanTw4/Check.olean` was absent after each of the first two builds and present after the last one. Lake reported Mathlib module-system suggestions and two unused-section-variable warnings. The logs retain them.

| Targets built so far | Modules in audit | Declarations | Lean `thmInfo` entries | Public reports | Axiom dependencies |
| --- | ---: | ---: | ---: | ---: | --- |
| [Main](build-kernel.log) | 38 | 2,097 | 1,516 | 17 | [Standard only](lean-kernel.log) |
| [Main and EgLean.Bridge](build-soundness.log) | 47 | 3,401 | 2,484 | 21 | [Standard only](lean-soundness.log) |
| [Default build](build-full.log) | 51 | 3,405 | 2,487 | 24 | [Standard plus one native evaluation](lean-full.log) |

The `thmInfo` counts include generated declarations. The public reports cover selected mathematical results. The dependency scan covers every declaration in the listed modules. Standard axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no admitted proofs. The additional generated axiom is

```text
EgLean.Tw4.tw4_closure_certified._native.native_decide.ax_1_1
```

[The audit code](../lean4/audit.py) checks the exact set of declarations using it. The width-four soundness implication does not use it. [The interface test](public-interface.txt) imports both entry points and applies the two global theorems with the same graph and degree hypothesis. See [the types printed by Lean](public-interface.log). To repeat the test from `lean4/` using a shell with input redirection, run `lake env lean --stdin < ../verification/public-interface.txt`. See [the build guide](../lean4/README.md) for the three audit commands.

## Data and independent computation

* [Source comparisons](sources.log) check all 38 original kernel modules against both inputs. The width-four proof was separated into a generic soundness module and a concrete theorem. The concrete data module, core graph definitions and cycle gluing sources were checked against their source copies. The shared interface and the public wrapper were added for this release.
* [Python replay](replay-python.log) used Python 3.12.16 with assertions enabled. The regenerated 18- and 2,460-piece JSON files matched byte for byte. Both sharpness edge lists matched after splitting into lines. Temporary directory names are replaced with `<scratch>` in the transcript.
* The [full Lean audit](lean-full.log) compared all 2,460 parsed graphs to [types4.json](../computation/types4.json) in order. The number of vertices, number of initial terminal labels and every adjacency list matched. The Lean implementation produced 234,360 placements and 9,810 normalized first placements.
* [Width-three](cpp-3.log) and [width-four](cpp-4.log) C++17 runs used GCC 8.1.0 with `-std=c++17 -O3 -Wall -Wextra -pedantic` and mode `all`. These are new runs. The width-four traversal considered 27,462,421,980 unordered pairs with repetition. The clean-path filter rejected 27,459,084,912, leaving 3,337,068 for direct cycle testing. There were 497,813 legal outputs, 2,460 distinct matches and zero missing types. Counts for modes `min` and `max` in the paper use the archived runs.
* The seven individual checks below produced the archived output line for line. Their arguments and the original report remain available under [referee/](../referee/). The independent computations provide a cross-check of the mathematics. They do not remove the native dependency in Lean.

Use the [project instructions](../README.md) for both full traversals and the Python regeneration. Run the following additional checks from `graph-theory/erdos-gyarfas/`.

```sh
python -B referee/crosscheck.py
python -B referee/hand.py
python -B referee/sharp.py
python -B referee/gadgets.py
python -B referee/prior_width.py
python -B referee/abelian_audit.py
python -B referee/expansion_audit.py
```

## Paper

[The 19-page PDF](../paper/main.pdf) was built from [main.tex](../paper/main.tex) with Tectonic 0.17.0 using cached resources. The [compiler transcript](tex.log) records the build. All pages were rendered for layout checks. No overfull boxes, unresolved references or missing glyphs were reported. To compile with Tectonic, run `tectonic --untrusted main.tex` from a working copy of `paper/`. A new PDF can have a different hash due to metadata and toolchain differences.

