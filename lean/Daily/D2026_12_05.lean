import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-05. -/
namespace Daily.D2026_12_05
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~~~~.~~~~",
   "~~~~~.~~~~",
   "~~~~~...C~",
   "~~~~.....~",
   "~.~~...C~~",
   "~.......~~",
   "~..0....~~",
   "~...H...~~",
   ".....0...~",
   ".~G.C.....",
   "..~....~~~"] 7

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [5, 80, 99, 103, 104, 105, 106]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨0, 1, [⟨1, 5, [], 5⟩, ⟨1, 80, [], 80⟩, ⟨1, 90, [], 90⟩, ⟨1, 99, [], 99⟩, ⟨1, 100, [], 100⟩, ⟨1, 101, [], 101⟩, ⟨1, 103, [], 103⟩, ⟨1, 104, [], 104⟩, ⟨1, 105, [], 105⟩, ⟨1, 106, [], 106⟩]⟩

/-- The solution is legal, encloses the horse, scores 70, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 70) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 70 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_05
