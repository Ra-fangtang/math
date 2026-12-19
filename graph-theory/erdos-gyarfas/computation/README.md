# Erdős–Gyárfás at treewidth three and four

The unrestricted conjecture is left open. The main result here concerns arbitrary order, with no planarity, regularity or connectivity condition. The graphs are finite, nonempty, simple and undirected and have minimum degree at least three.

| Treewidth at most | A simple cycle is forced at one of these lengths | Proof | Connected cubic example requiring the last length |
|---|---|---|---|
| 3 | 4, 8, 16 | [Hand proof](../paper/treewidth3.md) | [60 vertices](sharp3.edges) · [Generator](sharp3.py) |
| 4 | 4, 8, 16, 32 | [Computer-assisted proof](../paper/treewidth4.md) | [122 vertices](sharp4.edges) · [Generator](sharp4.py) |

Both examples satisfy the conjecture. Their edge lists use zero-based labels, one undirected edge per line. The sharpness assertion concerns the length forced in each class. There is no assertion that either example has the smallest possible order.

## Checking the main result

Run from this directory using Python 3.10 or newer. Only the standard library is needed. All programs run locally. Use the normal interpreter with assertions enabled.

1. Run `python audit.py` for small-graph tests and checks on every piece in [types3.json](types3.json) and [types4.json](types4.json). In the original workspace, `python audit.py --workspace` also uses the pre-existing full-path search in the parent directory. That optional check requires the original workspace file.
2. Run `python sharp3.py` and `python sharp4.py` to verify both examples and emit their edge lists. Checks and cycle witnesses go to standard error.
3. Run `python closure.py 3` and `python closure.py 4 --verbose` to recompute the finite lists from scratch, including the check for smaller boundaries. Use `--dump` with an unused filename to save a regenerated list. The expected counts are 18 and 2,460.
4. Run `python replay.py` to check closure of the stored lists by a second enumeration of placements. It shares the cycle, path-profile and isomorphism routines with the generator. See the proof for precisely what is checked.

The hand proof at width three requires no program. At width four the computation is part of the proof. Testing only the listed pieces would not exclude missing cases.

## Further results

* [Abelian lifts](../paper/abelian.md) gives a sharp bound for a class of cubic bases obtained by replacing vertices with cycles. Run `python abelian_check.py` for the small cases and a 509-sheet example.
* [Triangle replacements](../paper/expansion.md) gives an interval of exact cycle lengths under expansion and a separator consequence. Run `python expansion_check.py` for the local checks. The small examples do not meet the asymptotic theorem's numerical threshold.

For the scope of Lean verification and the role of compiled evaluation, see the [Lean guide](../lean4/README.md). This directory contains the separate Python calculations.
