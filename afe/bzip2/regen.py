#!/usr/bin/env python3
"""Regenerate the fixture's blocks with arm64-decompile and compare them with what is committed.

    afe/bzip2/regen.py --tool PATH [F...]           regenerate each fn/<F> in a temporary directory
                                                    and compare (all functions when none is named)
    afe/bzip2/regen.py --tool PATH --update [F...]  write the regenerated blocks into fn/<F>

A function is a directory fn/<F> with a `decompile.toml`. The comparison skips each generated
file's module doc (`/-! ... -/`), which records local paths and tool versions. Exit status 1 if a
function fails to decompile or its blocks differ from the committed ones.
"""

import argparse
import difflib
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

# With `shards`, the decompiler names the shard modules after the path from the nearest directory
# with a lakefile and an `Arm64/` or `.git`; name them as this package does: `fn.<f>.Decomp.Meta`.
# (As in afe-oss projects/bzip2/prooflib/scripts/prooflib.py.)
SHARD_IMPORT_RE = re.compile(
    r"^((?:public )?import )\S*?(Decomp\.(?:Meta|Shard\d+)|\b(?:Meta|Shard\d+))$", re.M)


def functions(names: list[str]) -> list[str]:
    have = sorted(p.parent.name for p in (HERE / "fn").glob("*/decompile.toml"))
    for n in names:
        if n not in have:
            sys.exit(f"no fn/{n}/decompile.toml")
    return names or have


def generate(tool: str, fn: str, base: Path) -> subprocess.CompletedProcess:
    """Decompile fn into base/fn/<fn> (base holds a copy of the atoms)."""
    (base / "fn" / fn).mkdir(parents=True, exist_ok=True)
    p = subprocess.run([tool, "--config", str(HERE / "fn" / fn / "decompile.toml"), "-q",
                        "--base-dir", str(base)], cwd=HERE, text=True, capture_output=True)
    if p.returncode == 0:
        for f in (base / "fn" / fn).rglob("*.lean"):
            text = f.read_text()
            fixed = SHARD_IMPORT_RE.sub(
                lambda m: m.group(1) + f"fn.{fn}.Decomp." + m.group(2).removeprefix("Decomp."),
                text)
            if fixed != text:
                f.write_text(fixed)
    return p


def body(path: Path) -> list[str]:
    out, skip = [], False
    for line in path.read_text().splitlines():
        if line == "/-!":
            skip = True
        elif skip and line == "-/":
            skip = False
        elif not skip:
            out.append(line)
    return out


def generated(d: Path) -> dict[str, Path]:
    """The generated files of a function directory: Decomp.lean and Decomp/*.lean."""
    files = [d / "Decomp.lean"] if (d / "Decomp.lean").exists() else []
    files += sorted((d / "Decomp").glob("*.lean")) if (d / "Decomp").is_dir() else []
    return {str(f.relative_to(d)): f for f in files}


def compare(new: Path, old: Path) -> list[str]:
    a, b = generated(new), generated(old)
    fails = [f"{k}: not committed" for k in sorted(a.keys() - b.keys())]
    fails += [f"{k}: no longer generated" for k in sorted(b.keys() - a.keys())]
    for k in sorted(a.keys() & b.keys()):
        x, y = body(b[k]), body(a[k])
        if x != y:
            diff = list(difflib.unified_diff(x, y, f"committed/{k}", f"regenerated/{k}",
                                             lineterm="", n=1))
            fails.append(f"{k}: differs ({len(diff)} diff lines)\n" + "\n".join(diff[:40]))
    return fails


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tool", required=True, help="the arm64-decompile binary")
    ap.add_argument("--update", action="store_true", help="write the blocks into fn/<F>")
    ap.add_argument("fns", nargs="*")
    args = ap.parse_args()
    bad = []
    with tempfile.TemporaryDirectory() as t:
        base = Path(t)
        shutil.copytree(HERE / "Bzip2ProofLib", base / "Bzip2ProofLib")
        for fn in functions(args.fns):
            p = generate(args.tool, fn, base)
            if p.returncode != 0:
                bad.append(fn)
                print(f"{fn}: FAILED to decompile\n{(p.stderr or p.stdout).strip()}")
                continue
            new, old = base / "fn" / fn, HERE / "fn" / fn
            if args.update:
                shutil.rmtree(old / "Decomp", ignore_errors=True)
                (old / "Decomp.lean").unlink(missing_ok=True)
                for k, f in generated(new).items():
                    (old / k).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(f, old / k)
                print(f"{fn}: written")
                continue
            fails = compare(new, old)
            if fails:
                bad.append(fn)
                print(f"{fn}: DIFFERS\n  " + "\n  ".join(fails))
            else:
                print(f"{fn}: same")
    print(f"regen: {len(bad)} of {len(functions(args.fns))} functions failed or differ"
          + (f": {' '.join(bad)}" if bad else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
