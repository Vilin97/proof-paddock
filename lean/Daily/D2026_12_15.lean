import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-15. -/
namespace Daily.D2026_12_15
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~~~..C..",
   "~~.....~~",
   "~~~~.0~~~",
   "~~~~..~~~",
   "~~~~...~~",
   "~~~~0..~~",
   "~~...~~~~",
   ".........",
   "......H..",
   "~~~~~~.~~"] 8

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [4, 5, 15, 63, 71, 72, 80, 87]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨0, 1, [⟨1, 4, [], 4⟩, ⟨1, 5, [], 5⟩, ⟨4, 6, [], 6⟩, ⟨1, 7, [], 7⟩, ⟨1, 8, [], 8⟩, ⟨1, 15, [6], 6⟩, ⟨1, 63, [], 63⟩, ⟨1, 71, [], 71⟩, ⟨1, 72, [], 72⟩, ⟨1, 80, [], 80⟩, ⟨1, 87, [], 87⟩]⟩

/-- The solution is legal, encloses the horse, scores 31, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 31) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 31 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_15
