"""Restore this project's pinned Mathlib binaries offline, without a source build."""
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "vendor" / "mathlib-59eeb892.zip"
DIGEST = "c80592bb7a6be2233ab61d3c1d500a4c4dd441701e7774240aa3c854afe00b24"
DEPS = ("aesop", "batteries", "importGraph", "LeanSearchClient", "plausible",
        "proofwidgets", "Qq")


def restore():
    digest = sha256()
    with ARCHIVE.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            digest.update(chunk)
    if digest.hexdigest() != DIGEST:
        raise ValueError("The precompiled cache does not match the expected SHA-256.")
    get = lambda *args: subprocess.check_output(args, cwd=ROOT, text=True).strip()
    version = get("lean", "--version")
    if "4.38.0-rc1" not in version:
        raise RuntimeError("Use the toolchain from lean-toolchain. Found " + version)
    leantar = Path(get("lean", "--print-prefix")) / "bin" / (
        "leantar.exe" if os.name == "nt" else "leantar")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT, prefix="ltar-") as tmp:
        with zipfile.ZipFile(ARCHIVE) as z:
            names = z.namelist()
            if len(names) != 3372 or any(Path(x).name != x or not x.endswith(".ltar") for x in names):
                raise ValueError("Unexpected cache inventory")
            z.extractall(tmp)
        lines = "".join(str(Path(tmp).name + "/" + x) + "\n" for x in names)
        subprocess.run([str(leantar), "-x", "-"], cwd=ROOT, check=True,
                       input=lines.encode("ascii"))
    library = Path(".lake/build/lib/lean")
    for package in DEPS:
        src = ROOT / ".lake/packages" / package / library
        shutil.copytree(src, ROOT / library, dirs_exist_ok=True)
    basic = ROOT / library / "Mathlib/Combinatorics/SimpleGraph/Basic.olean"
    if not basic.is_file():
        raise RuntimeError("SimpleGraph.Basic missing after decompression.")
    print("Restored", len(names), "precompiled module archives.")


if __name__ == "__main__":
    restore()

