"""Rebuild this source snapshot in a new temporary directory and audit its theorems."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
FORMAL_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
UPSTREAM_STATEMENT = "OMAStatements.S_wp_hodge_conjecture"
STATEMENT_SHA256 = "6954a057e3d9887865477bcf824615de844795b7ee87f69b761aa3e11f847ced"
AUDIT_SHA256 = "1e86df220738661c9b2c22c3a2d63358a0ccb8862f8a378d74797f4e2b46658b"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SIBLINGS = {"segre-fourfold", "relative-excision-v433"}
IMPORTS = re.compile(r"^(?:(?:public|private|meta) )*import ([\w.]+)", re.M)


def output(cmd, cwd, env=None):
    return subprocess.check_output(cmd, cwd=cwd, env=env, text=True).strip()


def prepare_sources(source_dir):
    manifest = json.loads((ROOT / "sources.json").read_text(encoding="utf-8"))
    if manifest[UPSTREAM_STATEMENT]["sha256"] != STATEMENT_SHA256:
        raise ValueError("The official problem statement digest changed")
    graph = {}
    for name, entry in manifest.items():
        relative = Path(*name.split(".")).with_suffix(".lean")
        source = ROOT / "src" / relative
        sibling = entry.get("sibling")
        if not source.is_file() and sibling in SIBLINGS:
            source = ROOT.parent / sibling / relative
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError(f"Source digest mismatch: {source}")
        target = source_dir / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        imports = set(IMPORTS.findall(data.decode("utf-8")))
        unexpected = {n for n in imports - manifest.keys() if n.split(".")[0] != "Mathlib"}
        if unexpected:
            raise ValueError(f"Unlisted dependencies of {name}: {sorted(unexpected)}")
        graph[name] = imports & manifest.keys()
    return graph


def audit_results(log, audit_text):
    expected = re.findall(r"^#print axioms ([\w.]+)$", audit_text, re.M)
    results = re.findall(
        r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    if not expected or [name for name, _ in results] != expected:
        raise ValueError(f"Incomplete axiom audit:\n{log}")
    for name, listed in results:
        axioms = {a.strip() for a in listed.split(",") if a.strip()}
        if axioms - ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(axioms)}")
    print(log, end="", flush=True)
    return len(results)


def verify(formal, jobs):
    formal = formal.resolve()
    for directory, expected in [(formal, FORMAL_REV),
                                (formal / ".lake/packages/mathlib", MATHLIB_REV)]:
        actual = output(["git", "rev-parse", "HEAD"], directory)
        if actual != expected:
            raise ValueError(f"Expected {expected} at {directory}, got {actual}")
    version = output(["lean", "--version"], formal)
    if not re.search(r"\bversion 4\.33\.1\b", version):
        raise ValueError(f"Expected Lean 4.33.1, got {version}")
    print(version, "\nformal-conjectures", FORMAL_REV, "\nmathlib", MATHLIB_REV, flush=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    paths = output(["lake", "env", "printenv", "LEAN_PATH"], formal, env).split(os.pathsep)
    lake_paths = [str((formal / path).resolve()) for path in paths if path]
    with tempfile.TemporaryDirectory(prefix="segre-cellular-") as tmp:
        work = Path(tmp)
        src, build = work / "src", work / "build"
        graph = prepare_sources(src)
        audit_text = (ROOT / "Audit.lean").read_text(encoding="utf-8")
        if hashlib.sha256(audit_text.encode("utf-8")).hexdigest() != AUDIT_SHA256:
            raise ValueError("The list of audited declarations changed")
        (src / "Audit.lean").write_text(audit_text, encoding="utf-8")
        env["LEAN_PATH"] = os.pathsep.join([str(build), *lake_paths])
        def compile_module(name):
            relative = Path(*name.split(".")).with_suffix(".lean")
            target = build / relative.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            cmd = ["lean", "-j", "2", "-R", ".", "-o", str(target), str(relative)]
            result = subprocess.run(cmd, cwd=src, env=env, text=True, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f"{name}:\n{result.stdout}")
            placeholders = re.findall(r"declaration uses [`']sorry[`']", result.stdout)
            if len(placeholders) != (1 if name == UPSTREAM_STATEMENT else 0):
                raise ValueError(f"Unexpected placeholder warnings for {name}:\n{result.stdout}")
            return result.stdout
        done, pending, running = set(), set(graph), {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while pending or running:
                ready = sorted(m for m in pending if graph[m] <= done)
                for name in ready[:jobs - len(running)]:
                    running[pool.submit(compile_module, name)] = name
                    pending.remove(name)
                if not running:
                    raise ValueError(f"Dependency cycle: {sorted(pending)}")
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    name = running.pop(future)
                    future.result()
                    done.add(name)
                    print(f"[{len(done)}/{len(graph)}] {name}", flush=True)
        count = audit_results(compile_module("Audit"), audit_text)
        print(f"Verified {len(done)} source modules and {count} axiom audits.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path, help="pinned formal-conjectures checkout")
    parser.add_argument("--jobs", type=int, default=3, help="parallel Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    verify(args.formal, args.jobs)
