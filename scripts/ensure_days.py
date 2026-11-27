"""Make sure puzzles exist from yesterday through `--ahead` days from today (UTC)."""
import argparse, datetime, pathlib, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

ap = argparse.ArgumentParser()
ap.add_argument("--ahead", type=int, default=7)
args = ap.parse_args()
today = datetime.datetime.now(datetime.timezone.utc).date()
missing = []
for k in range(-1, args.ahead + 1):
    d = (today + datetime.timedelta(days=k)).isoformat()
    if not (ROOT / "site" / "levels" / f"{d}.json").exists():
        missing.append(d)
if missing:
    subprocess.run([sys.executable, str(ROOT / "solver" / "generate.py"), *missing,
                    "--out", str(ROOT / "site" / "levels"), "--lean", str(ROOT / "lean" / "Daily")], check=True)
else:
    print("all puzzles present")
