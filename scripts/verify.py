"""Build and replay the included proofs with Lean 4.36.0 and a built Mathlib."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TARGETS = {
    "upper": "DPaper",
    "lower": "LResults",
    "both": "VanDerWaerden",
}


def sources(target):
    ordered = {}
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        if name in visiting:
            raise RuntimeError(f"Cyclic import at {name}")
        visiting.add(name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        contents = (SRC / rel).read_text(encoding="utf-8-sig")
        for line in contents.splitlines():
            if not line.startswith("import "):
                continue
            dep = line[7:].strip()
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", dep):
                raise RuntimeError(f"Unexpected import in {name}: {line}")
            if not dep.startswith(("Mathlib.", "Init.")):
                visit(dep)
        ordered[name] = rel
        visiting.remove(name)

    visit(target)
    if target == "VanDerWaerden":
        extra = {p.relative_to(SRC) for p in SRC.rglob("*.lean")} - set(ordered.values())
        if extra:
            raise RuntimeError(f"Unaccounted proof sources: {extra}")
    return ordered


def check_mathlib(root):
    if not (root / ".lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Mathlib has not been built. See the instructions in README.md.")
    if (root / ".git").exists():
        commit = subprocess.check_output(
            ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
        ).strip()
        if commit != MATHLIB_REV:
            raise SystemExit(f"Expected Mathlib {MATHLIB_REV}, found {commit}")
        print("Mathlib checkout", commit, flush=True)
    else:
        print("Mathlib source is not a Git checkout. Check its revision separately.", flush=True)


def verify(args, output):
    target = TARGETS[args.paper]
    order = sources(target)
    lake = args.mathlib.resolve() / ".lake"
    paths = [output, lake / "build/lib/lean"]
    root = lake.parent
    # Lake installs transitive packages alongside Mathlib in a downstream
    # checkout, and inside it when Mathlib is the workspace root.
    packages = root.parent if root.parent.name == "packages" else lake / "packages"
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    for dep in manifest["packages"]:
        path = packages / dep["name"] / ".lake/build/lib/lean"
        if path.is_dir():
            paths.append(path)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def call(*command):
        result = subprocess.run(
            command, cwd=SRC, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8", errors="replace"
        )
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        return result.stdout

    if LEAN_REV not in call(args.lean, "--version"):
        raise SystemExit("This project uses Lean 4.36.0. Check lean-toolchain.")
    print(f"Target {target}, {len(order)} source modules", flush=True)
    if args.audit_only:
        print("Replaying existing objects. No source compilation in this mode.", flush=True)
    for name, rel in order.items():
        obj = output / rel.with_suffix(".olean")
        if not args.audit_only:
            print("Checking", name, flush=True)
            obj.parent.mkdir(exist_ok=True, parents=True)
            msg = call(args.lean, "-j2", "-DwarningAsError=true", "-o", str(obj), str(rel))
            if re.search(r"sorryAx|uses .sorry.|error:", msg):
                raise SystemExit(f"Unexpected diagnostic for {name}")
        if not obj.is_file():
            raise SystemExit(f"Missing object for {name}")
    call(args.lean, "-j2", "--run", str(ROOT / "audit" / "Check.lean"), args.paper, *order)
    if args.fresh_imports:
        call(args.checker, "--fresh", "-v", target)
    print(f"PASS {target}", flush=True)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=ROOT / ".lake/packages/mathlib",
                        help="Mathlib source directory with cached objects")
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    parser.add_argument("--paper", choices=TARGETS, default="both")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="Keep new objects in this nonexistent directory")
    mode.add_argument("--audit-only", type=Path, help="Replay previously built objects without rebuilding")
    parser.add_argument("--fresh-imports", action="store_true",
                        help="Additionally replay all imports with leanchecker-paranoid")
    parser.add_argument("--checker", help="Override the checker in the selected Lean toolchain")
    args = parser.parse_args()
    def executable(command):
        found = shutil.which(str(command))
        if not found:
            parser.error(f"Cannot find executable {command}")
        # Preserve elan shim names if they are symlinks.
        return os.path.abspath(found)

    args.lean = executable(args.lean)
    if args.fresh_imports:
        if not args.checker:
            prefix = subprocess.check_output(
                [args.lean, "--print-prefix"], cwd=SRC, encoding="utf-8"
            ).strip()
            suffix = ".exe" if os.name == "nt" else ""
            args.checker = Path(prefix) / "bin" / ("leanchecker-paranoid" + suffix)
        args.checker = executable(args.checker)
    check_mathlib(args.mathlib.resolve())
    if args.audit_only:
        verify(args, args.audit_only.resolve(strict=True))
    elif args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        verify(args, args.output.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vdw-") as path:
            verify(args, Path(path).resolve())


if __name__ == "__main__":
    main()
