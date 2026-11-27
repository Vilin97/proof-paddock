import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-11-25. -/
namespace Daily.D2026_11_25
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~~~~~~.~~~~~",
   "~~~~~C..~~~~~",
   "~.......~~~~~",
   "~.......~~~~~",
   "~~......~~~~~",
   "........C~~~~",
   ".~........H.~",
   ".~~~..~~....~",
   ".~~~.~~....C.",
   ".~~~~~~~~....",
   ".~~~~~~~....."] 7

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [7, 65, 116, 129, 139, 140, 141]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨0, 1, [⟨1, 7, [], 7⟩, ⟨1, 65, [], 65⟩, ⟨1, 78, [], 78⟩, ⟨1, 91, [], 91⟩, ⟨1, 104, [], 104⟩, ⟨1, 116, [], 116⟩, ⟨1, 117, [], 117⟩, ⟨1, 129, [], 129⟩, ⟨1, 130, [], 130⟩, ⟨1, 138, [], 138⟩, ⟨1, 139, [], 139⟩, ⟨1, 140, [], 140⟩, ⟨1, 141, [], 141⟩, ⟨1, 142, [], 142⟩]⟩

/-- The solution is legal, encloses the horse, scores 65, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 65) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 65 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_11_25
