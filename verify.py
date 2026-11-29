"""Replay all finite parts of the proof using Python and a C++20 compiler."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    root = Path(__file__).resolve().parent
    compiler = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
    if not compiler:
        raise SystemExit("Set CXX to a C++20 compiler (GCC or Clang).")
    subprocess.run([sys.executable, str(root / "verify_boundaries.py")], check=True)
    with tempfile.TemporaryDirectory() as build:
        for source in ("verify_pairs.cpp", "few_negatives.cpp", "verify_four_negatives.cpp"):
            suffix = ".exe" if os.name == "nt" else ""
            binary = Path(build) / (Path(source).stem + suffix)
            print(f"Compiling {source}", flush=True)
            subprocess.run([compiler, "-std=c++20", "-O3", str(root / source), "-o", str(binary)], check=True)
            subprocess.run([str(binary)], check=True)
    print("All checks passed: t(13) = 82.", flush=True)


if __name__ == "__main__":
    main()
