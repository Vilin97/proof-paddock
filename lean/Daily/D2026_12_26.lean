import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-26. -/
namespace Daily.D2026_12_26
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~~~~~.~~.",
   "~~~~~~....",
   "~~~~~~.C..",
   "~~~~~..C~.",
   "~~~~~CH.~.",
   "~~~~~..~~~",
   "~~...~....",
   "~......~~.",
   "......~~C."] 5

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [6, 19, 29, 69, 75]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨12, 5, [⟨5, 6, [], 6⟩, ⟨5, 9, [], 9⟩, ⟨5, 19, [], 19⟩, ⟨12, 27, [28, 29], 29⟩, ⟨4, 27, [26, 16, 6], 6⟩, ⟨5, 29, [], 29⟩, ⟨8, 37, [27, 26, 16, 6], 6⟩, ⟨5, 39, [], 39⟩, ⟨12, 46, [45, 35, 36, 37, 27, 17, 18, 19], 19⟩, ⟨7, 46, [56, 66, 67, 68, 69], 69⟩, ⟨5, 49, [], 49⟩, ⟨5, 55, [56, 66, 76, 75, 74, 84], 84⟩, ⟨5, 62, [72, 82], 82⟩, ⟨1, 63, [62, 72, 82], 82⟩, ⟨4, 63, [73, 83], 83⟩, ⟨3, 64, [63, 73, 83], 83⟩, ⟨2, 64, [74, 84], 84⟩, ⟨5, 66, [76, 75, 85], 85⟩, ⟨5, 67, [68, 69], 69⟩, ⟨5, 69, [], 69⟩, ⟨5, 71, [81], 81⟩, ⟨5, 72, [82], 82⟩, ⟨5, 73, [83], 83⟩, ⟨5, 74, [84], 84⟩, ⟨5, 75, [85], 85⟩, ⟨2, 76, [75, 85], 85⟩, ⟨5, 79, [], 79⟩, ⟨5, 80, [], 80⟩, ⟨5, 81, [], 81⟩, ⟨5, 82, [], 82⟩, ⟨5, 83, [], 83⟩, ⟨5, 84, [], 84⟩, ⟨5, 85, [], 85⟩, ⟨20, 88, [], 88⟩, ⟨5, 89, [], 89⟩]⟩

/-- The solution is legal, encloses the horse, scores 27, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 27) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 27 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_26
