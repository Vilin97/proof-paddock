"""Build generated site assets: levels/index.json and self-contained proofs/<date>.lean."""
import json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from bundle import library  # noqa: E402

SITE = ROOT / "site"


def daily_body(date: str) -> str:
    mod = "D" + date.replace("-", "_")
    text = (ROOT / "lean" / "Daily" / f"{mod}.lean").read_text()
    return "\n".join(l for l in text.splitlines() if not re.match(r"^import\s", l))


def main():
    levels = sorted((SITE / "levels").glob("2*.json"))
    index = []
    for f in levels:
        d = json.loads(f.read_text())
        index.append({k: d[k] for k in ("date", "width", "height", "budget", "optimum")})
    (SITE / "levels" / "index.json").write_text(json.dumps(index, separators=(",", ":")))
    out = SITE / "proofs"
    out.mkdir(exist_ok=True)
    lib = library()
    for item in index:
        (out / f"{item['date']}.lean").write_text(lib + "\n-- ===== Today's puzzle =====\n" + daily_body(item["date"]))
    print(f"{len(index)} levels indexed, proofs bundled into {out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
