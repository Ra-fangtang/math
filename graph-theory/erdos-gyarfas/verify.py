"""Check all files listed by the two distribution manifests, from any directory."""
import hashlib
from pathlib import Path
import re
import sys


def verify(folder):
    manifest = folder / "SHA256SUMS.txt"
    visited = set()
    for i, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), start=1):
        parts = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not parts:
            sys.exit(f"Malformed line {i} in {manifest}")
        expected, relative = parts.groups()
        path = (folder / relative).resolve()
        if not path.is_relative_to(folder) or path in visited or path == manifest:
            sys.exit(f"Invalid or repeated file {relative}")
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            sys.exit(f"Missing file or SHA-256 mismatch for {relative}")
        visited.add(path)
    if not visited:
        sys.exit(f"Empty manifest {manifest}")
    return visited


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    all_files = verify(root)
    nested = verify(root / "referee")
    if nested | {root / "referee" / "SHA256SUMS.txt"} != {
        p for p in all_files if p.is_relative_to(root / "referee")
    }:
        sys.exit("The two manifests disagree on the referee directory")
    print(f"PASS  {len(all_files)} listed files including {len(nested)} referee files and their manifest")

