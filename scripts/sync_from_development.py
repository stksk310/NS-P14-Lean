#!/usr/bin/env python3
"""Refresh NSP14/ from a checkout of the development repository.

    python3 scripts/sync_from_development.py ../NS-P14-Lean

Copies exactly the modules that `NSP14.Main` imports, directly or indirectly, removes copied
modules that are no longer needed, and records the source commit in DEVELOPMENT_COMMIT. It does
not touch Challenge.lean, Solution.lean, NOTICE, the metadata or the Lean and Mathlib versions, which
are pinned separately here.
"""
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(NSP14[\w.]*)", re.M)
EXTRA = ["NSP14/Additive/Kneser_SOURCE_LICENSE", "LICENSE"]


def git(source, *args):
    return subprocess.run(["git", "-C", str(source), *args], check=True,
                          capture_output=True, text=True).stdout.strip()


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    source = pathlib.Path(sys.argv[1]).resolve()
    if git(source, "status", "--porcelain", "--", "NSP14", *EXTRA):
        raise SystemExit("error: the development checkout has uncommitted changes")
    needed, stack = set(), ["NSP14.Main"]
    while stack:
        module = stack.pop()
        if module not in needed:
            needed.add(module)
            path = source / (module.replace(".", "/") + ".lean")
            stack += IMPORT.findall(path.read_text(encoding="utf-8"))
    if (ROOT / "NSP14").exists():
        shutil.rmtree(ROOT / "NSP14")
    for name in sorted(m.replace(".", "/") + ".lean" for m in needed) + EXTRA:
        (ROOT / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, ROOT / name)
    commit = git(source, "rev-parse", "HEAD")
    (ROOT / "DEVELOPMENT_COMMIT").write_text(commit + "\n", encoding="utf-8")
    print(f"copied {len(needed)} modules from {commit}")
    print("Now run `lake build` and scripts/verify-comparator.sh.")


if __name__ == "__main__":
    main()
