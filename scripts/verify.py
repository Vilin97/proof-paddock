"""Kernel-check daily proofs and record the result in each level's JSON.

For every level whose proof (library + puzzle) changed since it was last verified:
  1. compile lean/Daily/<module>.lean inside the pinned Lake project, and
  2. compile the self-contained site/proofs/<date>.lean with the Lean version
     that lean4web's `mathlib-stable` project runs, so the browser link works.
Both must succeed and `#print axioms` must list only Lean's standard axioms.
"""
import argparse, hashlib, json, os, pathlib, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN4WEB_TOOLCHAIN = "leanprover/lean4:v4.36.0"
AXIOMS = "solution_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]"


def proof_hash(date: str) -> str:
    return hashlib.sha256((ROOT / "site" / "proofs" / f"{date}.lean").read_bytes()).hexdigest()


def run(cmd, cwd):
    t = time.time()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr, time.time() - t


def check(output: str) -> bool:
    return AXIOMS in output and "error" not in output.lower().replace("errors", "")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="re-verify even if unchanged")
    ap.add_argument("--no-record", action="store_true")
    args = ap.parse_args()
    run_url = None
    if os.environ.get("GITHUB_RUN_ID"):
        run_url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
    lean_version = run(["lean", "--version"], ROOT / "lean")[1].strip()
    failures = []
    for f in sorted((ROOT / "site" / "levels").glob("2*.json")):
        level = json.loads(f.read_text())
        date = level["date"]
        h = proof_hash(date)
        if not args.all and level.get("verified", {}).get("hash") == h:
            continue
        mod = level["leanModule"].split(".")[-1]
        code1, out1, t1 = run(["lake", "env", "lean", f"Daily/{mod}.lean"], ROOT / "lean")
        code2, out2, t2 = run(["elan", "run", LEAN4WEB_TOOLCHAIN, "lean", str(ROOT / "site" / "proofs" / f"{date}.lean")], ROOT)
        ok = code1 == 0 and code2 == 0 and check(out1) and check(out2)
        print(f"{date}: {'OK' if ok else 'FAILED'}  project {t1:.1f}s, standalone {t2:.1f}s")
        if not ok:
            print(out1[-3000:], out2[-3000:], sep="\n----\n")
            failures.append(date)
            continue
        if not args.no_record:
            level["verified"] = {
                "hash": h,
                "lean": lean_version,
                "standaloneToolchain": LEAN4WEB_TOOLCHAIN,
                "seconds": round(t1, 1),
                "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            }
            if run_url:
                level["verifiedRun"] = run_url
            f.write_text(json.dumps(level, separators=(",", ":")))
    if failures:
        sys.exit(f"verification failed for: {', '.join(failures)}")


if __name__ == "__main__":
    main()
