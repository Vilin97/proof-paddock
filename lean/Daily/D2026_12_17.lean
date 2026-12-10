import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-17. -/
namespace Daily.D2026_12_17
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~.~~~~~~",
   "~..~...C~",
   "~~.......",
   "~.......S",
   "~........",
   "~.......~",
   "~~~...~.C",
   "C...H..S.",
   "~~~~~~..."] 7

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [2, 26, 34, 44, 61, 64, 69]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨0, 1, [⟨1, 2, [], 2⟩, ⟨1, 26, [], 26⟩, ⟨1, 34, [35], 35⟩, ⟨1, 44, [], 44⟩, ⟨1, 61, [62], 62⟩, ⟨4, 62, [], 62⟩, ⟨4, 63, [], 63⟩, ⟨1, 64, [63], 63⟩, ⟨1, 69, [70], 70⟩, ⟨1, 71, [], 71⟩, ⟨1, 78, [], 78⟩, ⟨1, 79, [], 79⟩, ⟨1, 80, [], 80⟩]⟩

/-- The solution is legal, encloses the horse, scores 42, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 42) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 42 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_17
