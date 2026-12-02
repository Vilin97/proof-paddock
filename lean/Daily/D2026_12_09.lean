import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-09. -/
namespace Daily.D2026_12_09
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~~~....~",
   "~~~....~~",
   "~~~~..S.~",
   "~~~~.....",
   "~~~~~~~..",
   "~...~~~S.",
   "....G.C..",
   "....~.H.C",
   "S~.......",
   "~~~~.....",
   "~~~~....."] 8

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [54, 61, 63, 70, 79, 87, 94, 95]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨2, 1, [⟨1, 4, [], 4⟩, ⟨1, 5, [], 5⟩, ⟨1, 6, [], 6⟩, ⟨1, 7, [], 7⟩, ⟨1, 12, [13, 4], 4⟩, ⟨1, 13, [4], 4⟩, ⟨1, 14, [5], 5⟩, ⟨1, 15, [6], 6⟩, ⟨1, 22, [23, 24], 24⟩, ⟨1, 23, [24], 24⟩, ⟨1, 25, [24], 24⟩, ⟨1, 31, [32, 33, 34, 35], 35⟩, ⟨1, 32, [33, 34, 35], 35⟩, ⟨1, 33, [24], 24⟩, ⟨1, 34, [43, 44], 44⟩, ⟨1, 35, [], 35⟩, ⟨1, 43, [44], 44⟩, ⟨1, 44, [], 44⟩, ⟨1, 53, [], 53⟩, ⟨1, 54, [], 54⟩, ⟨1, 56, [55, 54], 54⟩, ⟨1, 57, [56, 55, 54], 54⟩, ⟨1, 58, [59, 60, 61, 62], 62⟩, ⟨1, 58, [59, 68, 77, 86, 87, 88, 89], 89⟩, ⟨1, 58, [57, 56, 65, 64, 63], 63⟩, ⟨1, 58, [57, 66, 65, 64, 63], 63⟩, ⟨1, 59, [68, 77, 86, 95], 95⟩, ⟨1, 60, [61, 62], 62⟩, ⟨2, 60, [69, 70, 71], 71⟩, ⟨1, 60, [69, 78, 79, 80], 80⟩, ⟨1, 61, [52], 52⟩, ⟨1, 62, [], 62⟩, ⟨1, 63, [], 63⟩, ⟨1, 66, [75, 76, 85, 94], 94⟩, ⟨1, 69, [78, 79, 80], 80⟩, ⟨1, 70, [71], 71⟩, ⟨4, 71, [], 71⟩, ⟨1, 74, [75, 76, 85, 94], 94⟩, ⟨1, 78, [87, 96], 96⟩, ⟨1, 79, [88, 89], 89⟩, ⟨1, 80, [], 80⟩, ⟨1, 86, [95], 95⟩, ⟨1, 87, [96], 96⟩, ⟨1, 88, [97], 97⟩, ⟨1, 89, [], 89⟩, ⟨1, 94, [], 94⟩, ⟨1, 95, [], 95⟩, ⟨1, 96, [], 96⟩, ⟨1, 97, [], 97⟩, ⟨1, 98, [], 98⟩]⟩

/-- The solution is legal, encloses the horse, scores 34, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 34) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 34 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_09
