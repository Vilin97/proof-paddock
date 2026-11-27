"""Check that the website's JS rules agree with the Python reference on random wall sets."""
import json, random, subprocess, sys, pathlib, glob
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "solver"))
from flowcert import Board

cases = []
rng = random.Random(7)
for f in sorted(glob.glob(str(ROOT / "site/levels/2*.json"))):
    d = json.load(open(f))
    b = Board(d["rows"], d["budget"])
    sets = [d["solution"]] + [rng.sample(b.grass, rng.randint(0, min(len(b.grass), 12))) for _ in range(200)]
    for w in sets:
        r = b.reach(w)
        enclosed = not any(b.on_edge(i) for i in r)
        score = sum(__import__("flowcert").points(b.tiles[i]) for i in r) if enclosed else 0
        cases.append({"rows": d["rows"], "budget": d["budget"], "walls": w, "enclosed": enclosed, "score": score, "region": len(r)})
js = """
import { Board } from '%s/site/game.js';
const cases = JSON.parse(require('fs').readFileSync(0, 'utf8'));
""" % ROOT
script = f"""
const {{ Board }} = await import('{ROOT}/site/game.js');
const fs = await import('fs');
const cases = JSON.parse(fs.readFileSync(0, 'utf8'));
let bad = 0;
for (const c of cases) {{
  const b = new Board(c.rows, c.budget);
  const r = b.evaluate(new Set(c.walls));
  if (r.enclosed !== c.enclosed || r.score !== c.score || r.region.size !== c.region) bad++;
}}
console.log(JSON.stringify({{ cases: cases.length, mismatches: bad }}));
process.exit(bad ? 1 : 0);
"""
out = subprocess.run(["node", "--input-type=module", "-e", script], input=json.dumps(cases), capture_output=True, text=True)
print(out.stdout.strip(), out.stderr.strip())
sys.exit(out.returncode)
