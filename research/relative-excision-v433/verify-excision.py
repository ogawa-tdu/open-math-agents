"""Run from the snapshot with the pinned Lean and Mathlib on PATH and LEAN_PATH."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import subprocess

root = Path(__file__).resolve().parent
build = root / ".build"
build.mkdir(exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
modules = {}
for path in root.rglob("*.lean"):
    if build in path.parents:
        continue
    name = ".".join(path.relative_to(root).with_suffix("").parts)
    modules[name] = path
imports = {m: set(re.findall(r"^(?:public )?import ([\w.]+)", p.read_text(), re.M)) & modules.keys()
           for m,p in modules.items()}
done = set()
running = {}

def compile_module(m):
    src = modules[m]
    target = build / src.relative_to(root).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(["lean", "-R", ".", "-o", str(target), str(src.relative_to(root))],
                          cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = proc.stdout.decode("utf-8",errors="replace")
    (target.with_suffix(".log")).write_text(log,encoding="utf-8")
    if proc.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log:
        raise RuntimeError(f"{m}\n{log}")
    if m == "ExcisionAudit":
        print(log, end="",flush=True)
    print("OK",m,flush=True)

with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS","3"))) as pool:
    while len(done) != len(modules):
        for m,deps in imports.items():
            if m not in done and m not in running.values() and deps <= done:
                running[pool.submit(compile_module,m)] = m
        if not running:
            raise RuntimeError("Dependency cycle in the source snapshot")
        for future in wait(running,return_when=FIRST_COMPLETED).done:
            m = running.pop(future)
            future.result()
            done.add(m)
print("Verified",len(done),"modules",flush=True)
