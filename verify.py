#!/usr/bin/env python3
"""Verify the package, identify the advertised theorems, replay in a fresh kernel.

Requires only Python 3.10+ standard library and Lean 4.38.0-rc2. No Mathlib
checkout is needed to replay an already exported certificate.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EXPECTED = set("""Width53.uniform_gap OMA.S_g_relu_minimal_width_5_3.main OMA.solution Width53.Upper.width_eight Width53.sharp Width53.minimum_width Width53.Explicit.normalized_gap Width53.Explicit.polynomial_gap Width53.Explicit.real_formula_gap Width53.Explicit.unit_cube_gap Width53.Explicit.unit_cube_step""".split())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMMIT = "f0762daa887268d43a6198ba4c4eed7f8e3ad59b"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as data:
        for part in iter(lambda: data.read(2**20), b""):
            h.update(part)
    return h.hexdigest()


def check_files():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in manifest:
        expect, name = line.split("  ", maxsplit=1)
        path = (ROOT / name).resolve()
        require(ROOT in path.parents and name not in seen, "Invalid entry " + name)
        require(digest(path) == expect, "SHA-256 mismatch for " + name)
        seen.add(name)
    require({"Width53.lean", "certificate/Width53.ndjson.xz", "certificate/export.sha256"} <= seen,
            "Missing required hashes")
    print(f"Files verified: {len(seen)}", flush=True)


def unpack(target):
    h = hashlib.sha256()
    with lzma.open(ROOT / "certificate/Width53.ndjson.xz", "rb") as inp, target.open("wb") as out:
        for block in iter(lambda: inp.read(2**20), b""):
            h.update(block)
            out.write(block)
    expected = (ROOT / "certificate/export.sha256").read_text().split()[0]
    require(h.hexdigest() == expected, "Uncompressed certificate digest failed")
    print(f"Certificate SHA-256: {expected}", flush=True)


def identify(path):
    # Structure and names only. The kernel, not this inventory, validates the proof terms.
    names = {0: ""}
    axioms, thms = [], set()
    with path.open("rb") as f:
        meta = json.loads(f.readline())["meta"]
        require(meta["lean"]["githash"] == COMMIT, "Unexpected compiler revision in export")
        for raw in f:
            if b'"in":' in raw:
                obj = json.loads(raw)
                if "in" in obj:
                    part = obj["str"] if "str" in obj else obj["num"]
                    prefix = names[part["pre"]]
                    atom = part["str"] if "str" in part else str(part["i"])
                    names[obj["in"]] = (prefix + "." if prefix else "") + atom
            elif raw.startswith(b'{"axiom":'):
                row = json.loads(raw)["axiom"]
                require(not row["isUnsafe"], "Unsafe axiom encountered")
                axioms.append(names[row["name"]])
            elif raw.startswith(b'{"thm":'):
                row = json.loads(raw)["thm"]
                name = names[row["name"]]
                if name in EXPECTED:
                    require(isinstance(row["value"], int), "Missing proof for " + name)
                    thms.add(name)
    require(sorted(axioms) == sorted(AXIOMS), "Unexpected axiom list " + repr(axioms))
    require(EXPECTED == thms, "Missing theorems: " + repr(EXPECTED - thms))
    print("Axioms: " + ", ".join(sorted(axioms)), flush=True)
    print(f"All {len(thms)} named theorem records present, including Width53.minimum_width", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--paranoid", action="store_true", help="use leanchecker-paranoid")
    p.add_argument("--both", action="store_true", help="run the two Lean kernel builds in succession")
    p.add_argument("--inventory-only", action="store_true", help="file and declaration inventory only, no kernel check")
    p.add_argument("--prefix", type=Path, help="directory of a Lean installation containing bin/")
    args = p.parse_args()
    os.chdir(ROOT)
    check_files()
    with tempfile.TemporaryDirectory(prefix="width53-") as td:
        export = Path(td) / "Width53.ndjson"
        unpack(export)
        identify(export)
        if args.inventory_only:
            print("Inventory complete. Kernel replay was not requested.")
            return
        suffix = ".exe" if os.name == "nt" else ""
        prefix = args.prefix
        if not prefix:
            require(shutil.which("lean"), "Install the pinned Lean toolchain or pass --prefix.")
            prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        bin_dir = prefix / "bin"
        ver = subprocess.check_output([str(bin_dir / ("lean" + suffix)), "--version"], text=True)
        print(ver.strip(), flush=True)
        require("4.38.0-rc2" in ver and COMMIT in ver, "Use the pinned Lean release.")
        tools = ["leanchecker", "leanchecker-paranoid"] if args.both else [
            "leanchecker-paranoid" if args.paranoid else "leanchecker"]
        for name in tools:
            print("Replaying with " + name, flush=True)
            subprocess.run([str(bin_dir / (name + suffix)), "--from-export", str(export)], check=True)
        print("All requested kernel checks passed.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.CalledProcessError) as e:
        sys.exit(f"Verification failed: {e}")
