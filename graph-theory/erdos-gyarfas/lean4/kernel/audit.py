"""Read-only checks of the delivered sources and graph data. Run with Python 3.9+."""
from ast import literal_eval
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DATA = {
    3: (60, "d4cac80ace23b2873641dae8ac656a09639f40662f693f630a60fb3b46cbdd43"),
    4: (122, "d8607241357eecafce19a95cc47629f750b043663bea35e9a88fe241a0d2ca27"),
}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_edges(k, n, digest):
    raw = (ROOT / f"sharp{k}.edges").read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, f"changed source edge list {k}")
    source = [tuple(map(int, line.split())) for line in raw.splitlines()]
    lean = (ROOT / f"Sharp{k}Data.lean").read_text(encoding="utf-8")
    array = lean.split("def nb (u : V)", 1)[1].split("(#", 1)[1].split(" : Array", 1)[0]
    nb = literal_eval(array)
    check(len(nb) == n, "wrong order")
    directed = [(i, j) for i, row in enumerate(nb) for j in row]
    expected = source + [(v, u) for u, v in source]
    check(sorted(directed) == sorted(expected), f"edge mismatch for sharp{k}")
    check(len(set(directed)) == len(directed), "repeated edge")
    check(all(0 <= u < v < n for u, v in source), "invalid source edge")
    print(f"sharp{k}  {n} vertices, {len(source)} edges, all neighbor entries match")
    print(f"  source SHA-256  {digest}")


def regenerate():
    # Recreate only the generated source files in a temporary subdirectory.
    with tempfile.TemporaryDirectory(dir=ROOT, prefix="recheck-") as d:
        for k in DATA:
            shutil.copyfile(ROOT / f"sharp{k}.edges", Path(d) / f"sharp{k}.edges")
        for name in ("piece_book.py", "generate.py"):
            subprocess.run([sys.executable, "-B", str(ROOT / name)], cwd=d, check=True,
                           stdout=subprocess.DEVNULL)
        generated = sorted(Path(d).glob("*.lean"))
        check(len(generated) == 5, "incomplete regenerated sources")
        for p in generated:
            original = ROOT / p.name
            check(p.read_text(encoding="utf-8-sig") == original.read_text(encoding="utf-8-sig"),
                  f"regeneration differs for {p.name}")
        print("Regeneration matches all five generated Lean modules.")


def scan():
    lean_files = sorted(ROOT.glob("*.lean"))
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|"
                           r"extern|sorryAx|ofReduceBool|ofReduceNat)\b|debug\.skipKernelTC")
    for p in lean_files:
        text = p.read_text(encoding="utf-8-sig")
        hit = forbidden.search(text)
        check(not hit, f"review forbidden token in {p.name}")
    modules = {p.stem for p in lean_files}
    conf = (ROOT / "lakefile.toml").read_text(encoding="utf-8-sig")
    roots = set(literal_eval(conf.split("roots = ", 1)[1].strip()))
    check(roots == modules, "module list differs from Lake roots")
    reached, work = set(), ["Main"]
    while work:
        name = work.pop()
        if name in reached:
            continue
        reached.add(name)
        text = (ROOT / (name + ".lean")).read_text(encoding="utf-8-sig")
        work.extend(i for i in re.findall(r"^import (\w+)$", text, flags=re.M) if i in modules)
    check(reached == modules, f"unreachable modules {modules - reached}")
    print(f"Main reaches all {len(modules)} local modules. Source token scan passed.")


if __name__ == "__main__":
    scan()
    for width, data in DATA.items():
        check_edges(width, *data)
    regenerate()

