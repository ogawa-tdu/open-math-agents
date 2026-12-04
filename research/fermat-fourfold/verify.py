"""Replay the Fermat research files using the pinned Segre verifier and source manifest."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path, help="pinned formal-conjectures checkout")
    baseline = HERE.parent / "segre-cellular-comparison"
    if not baseline.is_dir():
        baseline = HERE.parent / "general-segre-package"
    sources = HERE / "src" if (HERE / "src").is_dir() else HERE.parent / "src"
    parser.add_argument("--baseline", type=Path, default=baseline)
    parser.add_argument("--sources", type=Path, default=sources)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    baseline = args.baseline.resolve()
    spec = importlib.util.spec_from_file_location("segre_verify", baseline / "verify.py")
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    prior = json.loads((baseline / "sources.json").read_bytes())
    audit = (HERE / "Audit.lean").read_bytes()

    with tempfile.TemporaryDirectory(prefix="fermat-sources-") as tmp:
        stage = Path(tmp)
        manifest = {}

        def collect(name):
            if name == "Mathlib" or name.startswith("Mathlib.") or name in manifest:
                return
            rel = Path(*name.split(".")).with_suffix(".lean")
            if name in prior:
                entry = prior[name]
                source = baseline / "src" / rel
                if not source.is_file():
                    source = baseline.parent / entry["sibling"] / rel
                data = source.read_bytes()
                if hashlib.sha256(data).hexdigest() != entry["sha256"]:
                    raise ValueError(f"Inherited source digest mismatch for {name}")
            else:
                data = (args.sources / rel).read_bytes()
            target = stage / "src" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            manifest[name] = {"sha256": hashlib.sha256(data).hexdigest()}
            for imported in runner.IMPORTS.findall(data.decode("utf-8")):
                collect(imported)

        for imported in runner.IMPORTS.findall(audit.decode("utf-8")):
            collect(imported)
        (stage / "sources.json").write_text(json.dumps(manifest), encoding="utf-8")
        (stage / "Audit.lean").write_bytes(audit)
        runner.ROOT = stage
        runner.AUDIT_SHA256 = hashlib.sha256(audit).hexdigest()
        runner.verify(args.formal, args.jobs)


if __name__ == "__main__":
    main()
