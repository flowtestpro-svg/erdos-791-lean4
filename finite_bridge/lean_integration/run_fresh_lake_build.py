#!/usr/bin/env python3
"""Rebuild every Erdos791 module, preserving pinned packages and reference files.

By default all new logs are under the disposable Lake directory. A maintainer
can explicitly refresh the published reference measurements with --update-reference.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update-reference", action="store_true",
                        help="also replace the archived build records after a successful build")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    root = here.parent.parent
    project = root / "lean" / "Erdos791"
    lake = project / ".lake"
    if not (lake / "packages").is_dir():
        parser.error("Initialize dependencies with 'lake exe cache get' in lean/Erdos791 first.")
    live = lake / "verification"
    live.mkdir(exist_ok=True)
    build = lake / "build"
    lib = build / "lib" / "lean"
    removed = []
    for directory in (lib / "Erdos791", build / "ir" / "Erdos791"):
        if directory.exists():
            shutil.rmtree(directory)
            removed.append(directory.relative_to(root).as_posix())
    for p in sorted(build.rglob("Erdos791.*")):
        if p.is_file():
            p.unlink()
            removed.append(p.relative_to(root).as_posix())

    lake_bin = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    started = time.time()
    with tempfile.TemporaryDirectory(dir=live, prefix="build-") as tmp:
        t0 = time.perf_counter()
        proc = subprocess.run([lake_bin, "build"], cwd=project,
                              env=dict(os.environ, TMPDIR=tmp), text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              check=False)
        elapsed = round(time.perf_counter() - t0, 3)
    log = proc.stdout or ""
    warnings = [s.strip() for s in log.splitlines()
                if re.search(r"(^|\s)warning:", s, re.I) or "⚠" in s]
    errors = [s.strip() for s in log.splitlines() if re.search(r"(^|\s)error:", s, re.I)]
    modules = [Path("Erdos791.lean")] + sorted(
        p.relative_to(project) for p in (project / "Erdos791").rglob("*.lean"))
    missing = [p.as_posix() for p in modules if not (lib / p.with_suffix(".olean")).is_file()]
    count = len(modules) - len(missing)
    ok = (proc.returncode == 0 and not warnings and not errors and not missing
          and count == 39 and "Build completed successfully" in log)
    report = {
        "lake_build_exit_code": proc.returncode,
        "build_time_seconds": elapsed,
        "warning_count": len(warnings), "error_count": len(errors),
        "warning_lines": warnings, "error_lines": errors,
        "removed_before_build": removed, "built_olean_count": count,
        "missing_modules": missing,
    }
    def write_records(out: Path) -> None:
        log_path = out / "fresh_lake_build.log"
        log_path.write_text(log, encoding="utf-8")
        data = dict(report, log_path=log_path.relative_to(root).as_posix())
        if out == live:
            data["start_epoch"] = started
        (out / "fresh_lake_build_report.json").write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf-8")

    write_records(live)
    print(f"Fresh lake build exited {proc.returncode} in {elapsed:.3f}s.")
    print(f"Project modules {count}/{len(modules)}, warnings {len(warnings)}, errors {len(errors)}.")
    print("Live output in", live.relative_to(root))
    if not ok:
        print(log[-3000:])
        raise SystemExit(1)
    if args.update_reference:
        write_records(here)
        audit = root / "internal_audit"
        (audit / "fresh_lake_build.log").write_text(log, encoding="utf-8")
        (audit / "fresh_lake_build_start_epoch.txt").write_text(f"{started}\n", encoding="utf-8")
        (audit / "fresh_lake_build_exit.txt").write_text("EXIT_CODE=0\n", encoding="utf-8")
        print("Updated reference build records. Refresh the manuscript timing and manifest.")


if __name__ == "__main__":
    main()
