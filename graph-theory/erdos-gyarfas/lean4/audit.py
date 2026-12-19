"""Audit the built Lean modules. Requires the pinned Lean version and Python 3.9+."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
NATIVE = "EgLean.Tw4.tw4_closure_certified._native.native_decide.ax_1_1"
EVALUATED = ["EgLean.Tw4.tw4_closure_certified", "EgLean.erdos_gyarfas_treewidth_le_four",
             "erdos_gyarfas_tw4"]
STANDARD = ["propext", "Classical.choice", "Quot.sound"]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def lean(code):
    p = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, cwd=HERE,
                       encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout[:4000])
        p.check_returncode()
    return p.stdout


def modules(folder):
    base = HERE / folder
    return sorted(".".join(f.relative_to(base).with_suffix("").parts)
                  for f in base.rglob("*.lean") if ".lake" not in f.parts)


def declarations(full, soundness):
    targets = ["Main"]
    roots = modules("kernel")
    check(len(roots) == 38, "unexpected number of kernel modules")
    if full or soundness:
        targets.append("EgLean" if full else "EgLean.Bridge")
        ref = modules("reflection")
        check(len(ref) == 13, "unexpected number of reflection modules")
        if soundness:
            ref = sorted(set(ref) - {"EgLean", "EgLeanTw4", "EgLeanTw4.Check", "EgLean.Treewidth4"})
            check(len(ref) == 9, "unexpected list of soundness modules")
        roots += ref
        for f in (HERE / "reflection").rglob("*.lean"):
            src = f.read_text(encoding="utf-8-sig")
            check(not re.search(r"\b(sorry|admit|sorryAx|unsafe|axiom|extern|implemented_by|"
                                r"ofReduceBool|ofReduceNat)\b|debug\.skipKernelTC", src),
                  f"unexpected token in {f.name}")
            check(len(re.findall(r"(?m)^\s*native_decide\s*$", src)) ==
                  int(f.relative_to(HERE / "reflection").as_posix() == "EgLeanTw4/Check.lean"),
                  f"unexpected native invocation count in {f.name}")
    imports = "".join(f"import {t}\n" for t in targets)
    audit = r"""
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let roots : Array String := #ROOTS
  let mut names : Array Name := #[]
  let mut modules := 0
  let mut thms := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if roots.contains name.toString then
      modules := modules + 1
      let mut count := 0
      for ci in data.constants do
        if ci matches .axiomInfo _ then
          IO.println s!"AXIOM {ci.name}"
        if ci matches .thmInfo _ then
          count := count + 1
        names := names.push ci.name
      thms := thms + count
      IO.println s!"{name} declarations={data.constants.size} thmInfo={count}"
  unless modules == roots.size && thms > 0 do throwError "module or theorem count failed"
  let req : Lean.CollectAxioms.Request := {
    imports := #[TARGETS]
    searchPath := (← searchPathRef.get).toArray
    consts := names }
  let deps ← Lean.CollectAxioms.handleRequest req {}
  unless deps.size == names.size do throwError "missing entries"
  let mut used : NameSet := {}
  for name in names, axs in deps do
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        IO.println s!"EXTRA {name} {ax}"
      used := used.insert ax
  IO.println s!"TOTAL modules={modules} declarations={names.size} thmInfo={thms} axioms={used.toArray.qsort Name.lt}"
"""
    audit = audit.replace("ROOTS", json.dumps(roots)).replace(
        "TARGETS", ", ".join("{module := `" + t + "}" for t in targets))
    prints = []
    for f in ["kernel/Main.lean"] + (["reflection/EgLean.lean"] if full else []):
        prints.extend(re.findall(r"^#print axioms (\S+)", (HERE/f).read_text(encoding="utf-8-sig"), re.M))
    if soundness:
        prints += ["EG.treewidth_iff_reflection", "EG.cycle_iff_reflection",
                   "EgLean.checkTw4Closure_sound", "erdos_gyarfas_tw4_of_check"]
    check(len(prints) == (24 if full else (21 if soundness else 17)), "unexpected list of public theorems")
    report = lean(imports + audit + "".join(f"#print axioms {t}\n" for t in prints))
    print(report, end="")
    check("TOTAL modules=" in report, "no audit output")
    declared = re.findall(r"^AXIOM (\S+)$", report, re.M)
    extra = re.findall(r"^EXTRA (\S+) (\S+)$", report, re.M)
    check(declared == ([NATIVE] if full else []), "unexpected local axiom declaration")
    expected = [NATIVE, *EVALUATED] if full else []
    check(sorted(extra) == sorted((n, NATIVE) for n in expected), "unexpected dependencies")
    for t in prints:
        if f"'{t}' does not depend on any axioms" in report:
            check(t not in EVALUATED, f"missing expected dependency for {t}")
            continue
        match = re.search(r"'" + re.escape(t) + r"' depends on axioms:\s*\[([^\]]*)\]", report)
        check(match, f"missing report for {t}")
        xs = set(re.split(r",\s*", match.group(1).strip()))
        check(xs <= set(STANDARD + ([NATIVE] if t in EVALUATED else [])) and
              ((NATIVE in xs) == (t in EVALUATED)), f"bad dependency set for {t}")


def tables():
    output = lean("""import EgLeanTw4.Cert
open EgLean.Tw4
#eval show IO Unit from do
  for p in types4Pieces do
    IO.println ("ROW [" ++ toString p.g.n ++ "," ++ toString p.b ++ "," ++
      toString (p.g.adj.toList.map Array.toList) ++ "]")
  let (labels, firsts) := buildLabels types4Pieces
  IO.println s!"SIZES {types4Pieces.size} {labels.size} {firsts.size}"
""")
    rows = [json.loads(s[4:]) for s in output.splitlines() if s.startswith("ROW ")]
    data = json.loads((HERE.parent/"computation/types4.json").read_bytes())
    check(len(data) == len(rows) == 2460, "wrong number of rows")
    for i, (row, record) in enumerate(zip(rows, data)):
        n, b = record["n"], record["b"]
        adj = [[] for _ in range(n)]
        for u, v in record["edges"]:
            check(0 <= u < v < n, f"invalid endpoints in row {i}")
            adj[u].append(v)
            adj[v].append(u)
        check(row == [n, b, adj], f"Lean / JSON mismatch at index {i}")
    check("SIZES 2460 234360 9810" in output.splitlines(), "wrong placement counts")
    print("Lean vs types4.json matched 2460 ordered pieces, terminal counts and all adjacency lists.")
    print("Lean buildLabels returned 234360 placements and 9810 normalized first placements.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--with-soundness", action="store_true",
                       help="audit Main and EgLean.Bridge without importing any native certificate")
    modes.add_argument("--kernel-only", action="store_true", help="only audit Main and its imports")
    args = parser.parse_args()
    subprocess.run([sys.executable, "-B", "audit.py"], cwd=HERE/"kernel", check=True)
    full = not (args.kernel_only or args.with_soundness)
    declarations(full, args.with_soundness)
    if full:
        tables()
    print("PASS")

