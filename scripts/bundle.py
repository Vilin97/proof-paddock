"""Concatenate the proof library into one self-contained Lean file (for lean4web)."""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent / "lean"
MODULES = [
    "EncloseHorseVerified/Reachability.lean",
    "EncloseHorseVerified/Game.lean",
    "EncloseHorseVerified/FiniteSearch.lean",
    "EncloseHorseVerified/Solver.lean",
    "EncloseHorseVerified/Bounds.lean",
    "Paddock/FlowCert.lean",
]

HEADER = """import Std

/-!
# Proof Paddock — self-contained optimality proof

Everything needed is in this one file: the game rules (`Board`, `reach`, `score`,
`admissible`, `Optimal`), the flow-certificate checker, its soundness proof, and
today's puzzle. The final theorem `solution_optimal` is checked by Lean's kernel
with `decide +kernel`. Expect `#print axioms` to list only Lean's standard axioms.

Game rules and spec: https://github.com/Vilin97/EncloseHorseVerified (MIT).
-/
"""


def library() -> str:
    parts = [HEADER]
    for m in MODULES:
        text = (ROOT / m).read_text()
        body = "\n".join(l for l in text.splitlines() if not re.match(r"^import\s", l))
        parts.append(f"\n-- ===== {m} =====\n{body.strip()}\n")
    return "\n".join(parts)


if __name__ == "__main__":
    sys.stdout.write(library())
