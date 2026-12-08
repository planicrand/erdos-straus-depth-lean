#!/usr/bin/env python3
"""Build the quarter-range theorem from its three repository source roots."""
import argparse
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", re.MULTILINE)
HERE = Path(__file__).resolve().parent
WEIGHTED = HERE.parent / "weighted-crt"
LOCAL_SAFETY = HERE.parent / "local-safety"


def module_file(module: str, ext: str) -> Path:
    return Path(*module.split(".")).with_suffix(ext)


def source(module: str) -> tuple[Path, Path] | None:
    rel = module_file(module, ".lean")
    # Only the CRTNoncover library is inherited from local-safety. Other
    # modules of the same name must resolve to the weighted-CRT sources.
    roots = (HERE, WEIGHTED, LOCAL_SAFETY) if module.startswith("CRTNoncover.") else (HERE, WEIGHTED)
    return next(((root, root / rel) for root in roots if (root / rel).is_file()), None)


def resolve():
    order = []
    seen = set()
    active = set()
    external = set()

    def visit(module):
        if module in seen:
            return
        if module in active:
            raise SystemExit(f"cyclic local import: {module}")
        location = source(module)
        if location is None:
            external.add(module)
            return
        root, path = location
        active.add(module)
        dependencies = IMPORT.findall(path.read_text(encoding="utf-8"))
        for dep in dependencies:
            visit(dep)
        active.remove(module)
        seen.add(module)
        order.append((module, root, path, dependencies))

    visit("V16Audit")
    return order, external


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, default=HERE / ".build")
    parser.add_argument("--list-sources", action="store_true",
                        help="Resolve the local dependency graph without invoking Lean")
    args = parser.parse_args()
    order, external = resolve()
    if args.list_sources:
        for module, root, path, _ in order:
            print(f"{root.name}/{path.relative_to(root)}")
        print(f"{len(order)} local modules, {len(external)} external imports")
        return

    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.36.0," not in version:
        raise SystemExit(f"Expected Lean 4.36.0, found {version.strip()}")

    out = args.build_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    external_paths = [str(Path(path).resolve()) for path in env.get("LEAN_PATH", "").split(os.pathsep) if path]
    env["LEAN_PATH"] = os.pathsep.join([str(out), *external_paths])

    for module, root, src, dependencies in order:
        # Always elaborate the audit separately below. Its output is fresh
        # even when every .olean dependency was reused from this build dir.
        if module == "V16Audit":
            continue
        dst = out / module_file(module, ".olean")
        local_dependencies = [out / module_file(dep, ".olean") for dep in dependencies if source(dep)]
        if dst.is_file() and dst.stat().st_mtime_ns >= max(
                file.stat().st_mtime_ns for file in [src, *local_dependencies]):
            continue
        dst.parent.mkdir(parents=True, exist_ok=True)
        log = out / "logs" / module_file(module, ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        command = ["lean", "-j1", "--root=" + str(root), "-o", str(dst), str(src)]
        print(f"Building {module}", flush=True)
        with log.open("w", encoding="utf-8") as stream:
            result = subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            dst.unlink(missing_ok=True)
            print(log.read_text(encoding="utf-8"), file=sys.stderr)
            raise SystemExit(f"Lean failed: {shlex.join(command)}")

    audit = out / "axiom-audit.log"
    with audit.open("w", encoding="utf-8") as stream:
        result = subprocess.run(["lean", "-j1", "--root=" + str(HERE), str(HERE / "V16Audit.lean")],
                                env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        print(audit.read_text(encoding="utf-8"), file=sys.stderr)
        raise SystemExit("Lean failed during the axiom audit")
    subprocess.run([sys.executable, str(HERE / "check_axiom_audit.py"), str(audit)], check=True)
    print(f"Verified {len(order) - 1} local theorem dependencies and replayed the axiom audit.")


if __name__ == "__main__":
    main()
