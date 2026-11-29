import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-06. -/
namespace Daily.D2026_12_06
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~...~~~~~",
   "~~....~..~",
   "~~.......~",
   "~~.......~",
   "~~~~..~~~~",
   "~~........",
   "...H.C....",
   "~~C.C.....",
   "~~~~......",
   "~~~~~...~.",
   "~~~~~~~~~.",
   "~~~~~~~~.."] 9

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [2, 3, 4, 59, 60, 69, 79, 89]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨0, 1, [⟨1, 2, [], 2⟩, ⟨1, 3, [], 3⟩, ⟨1, 4, [], 4⟩, ⟨1, 59, [], 59⟩, ⟨1, 60, [], 60⟩, ⟨1, 69, [], 69⟩, ⟨1, 79, [], 79⟩, ⟨1, 89, [], 89⟩, ⟨1, 99, [], 99⟩, ⟨1, 109, [], 109⟩, ⟨1, 118, [], 118⟩, ⟨1, 119, [], 119⟩]⟩

/-- The solution is legal, encloses the horse, scores 61, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 61) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 61 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_06
