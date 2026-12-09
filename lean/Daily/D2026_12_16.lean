import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-16. -/
namespace Daily.D2026_12_16
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~.........",
   "........~~",
   "~~..S..~~~",
   "~~.....~~~",
   "~~.....~~~",
   "~~~~..H~~~",
   "~~~~....~~",
   "~~~~~...~~",
   "~~~~~..~~~",
   "~~.C.....~",
   "~~~~...S.S"] 9

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [3, 4, 5, 6, 7, 12, 96, 104, 105]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨6, 5, [⟨5, 1, [], 1⟩, ⟨5, 2, [], 2⟩, ⟨5, 3, [], 3⟩, ⟨5, 4, [], 4⟩, ⟨5, 5, [], 5⟩, ⟨5, 6, [], 6⟩, ⟨5, 7, [], 7⟩, ⟨5, 8, [], 8⟩, ⟨5, 9, [], 9⟩, ⟨5, 10, [], 10⟩, ⟨5, 11, [10], 10⟩, ⟨1, 12, [11, 10], 10⟩, ⟨4, 12, [11, 1], 1⟩, ⟨1, 13, [14, 4], 4⟩, ⟨4, 13, [3], 3⟩, ⟨3, 15, [14, 4], 4⟩, ⟨2, 15, [5], 5⟩, ⟨1, 16, [17, 7], 7⟩, ⟨4, 16, [15, 5], 5⟩, ⟨5, 17, [7], 7⟩, ⟨2, 25, [24, 14, 4], 4⟩, ⟨3, 25, [24], 24⟩, ⟨5, 32, [22, 12, 2], 2⟩, ⟨5, 34, [24], 24⟩, ⟨1, 42, [43, 33, 23, 13, 3], 3⟩, ⟨1, 42, [32, 22, 12, 2], 2⟩, ⟨1, 43, [33, 23, 13, 3], 3⟩, ⟨6, 56, [55, 45, 35, 25, 24], 24⟩, ⟨1, 56, [66, 65, 64, 54, 44, 34, 24], 24⟩, ⟨5, 56, [66, 65, 75, 85, 95, 105], 105⟩, ⟨6, 56, [46, 36, 26, 16, 6], 6⟩, ⟨5, 64, [54, 44, 34, 24], 24⟩, ⟨1, 65, [75, 85, 95, 105], 105⟩, ⟨5, 67, [77, 76, 86, 96, 97, 107], 107⟩, ⟨1, 77, [76, 86, 96, 106], 106⟩, ⟨6, 93, [94, 104], 104⟩, ⟨5, 96, [106], 106⟩, ⟨5, 97, [107], 107⟩, ⟨5, 98, [108], 108⟩, ⟨5, 104, [], 104⟩, ⟨5, 105, [], 105⟩, ⟨5, 106, [], 106⟩, ⟨5, 108, [], 108⟩]⟩

/-- The solution is legal, encloses the horse, scores 34, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 34) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 34 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_16
