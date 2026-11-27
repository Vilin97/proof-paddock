import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-03. -/
namespace Daily.D2026_12_03
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["........~~~",
   "...H.....C~",
   "...G~.....~",
   ".C.~~...~~~",
   "....~~~...~",
   ".~~~~~~...~",
   ".~~~~~~~~..",
   "...~~~~~~~~",
   "C..~~~~~~~~",
   "~~.~~~~~~~~"] 10

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [3, 4, 5, 6, 7, 13, 23, 33, 44, 76]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨39, 11, [⟨11, 0, [], 0⟩, ⟨11, 1, [], 1⟩, ⟨11, 2, [], 2⟩, ⟨11, 3, [], 3⟩, ⟨11, 4, [], 4⟩, ⟨11, 5, [], 5⟩, ⟨11, 6, [], 6⟩, ⟨11, 7, [], 7⟩, ⟨11, 11, [], 11⟩, ⟨11, 12, [11], 11⟩, ⟨11, 13, [12, 11], 11⟩, ⟨39, 14, [15, 4], 4⟩, ⟨11, 19, [18, 7], 7⟩, ⟨28, 20, [19, 18, 7], 7⟩, ⟨11, 20, [19, 30, 29, 28, 17, 6], 6⟩, ⟨5, 20, [31, 30, 29, 28, 17, 6], 6⟩, ⟨11, 22, [], 22⟩, ⟨11, 23, [22], 22⟩, ⟨11, 24, [23, 22], 22⟩, ⟨17, 25, [24, 23, 22], 22⟩, ⟨11, 25, [24, 23, 12, 11], 11⟩, ⟨11, 25, [24, 35, 34, 33], 33⟩, ⟨39, 25, [14, 13, 2], 2⟩, ⟨39, 25, [14, 3], 3⟩, ⟨11, 29, [28, 17, 6], 6⟩, ⟨11, 30, [29, 28, 17, 6], 6⟩, ⟨1, 31, [30, 29, 28, 17, 6], 6⟩, ⟨10, 31, [30, 29, 40, 39, 38, 27, 16, 5], 5⟩, ⟨11, 33, [], 33⟩, ⟨28, 34, [33], 33⟩, ⟨16, 34, [45, 44], 44⟩, ⟨11, 35, [34, 45, 44], 44⟩, ⟨11, 40, [39, 38, 27, 16, 5], 5⟩, ⟨11, 44, [], 44⟩, ⟨11, 46, [45, 44], 44⟩, ⟨1, 47, [46, 45, 44], 44⟩, ⟨11, 51, [40, 39, 38, 27, 16, 5], 5⟩, ⟨4, 52, [53, 64, 75, 76], 76⟩, ⟨7, 52, [51, 40, 39, 38, 27, 16, 5], 5⟩, ⟨11, 53, [64, 75, 76], 76⟩, ⟨11, 55, [], 55⟩, ⟨11, 62, [63, 64, 75, 76], 76⟩, ⟨11, 63, [64, 75, 76], 76⟩, ⟨2, 64, [75, 76], 76⟩, ⟨11, 66, [], 66⟩, ⟨11, 76, [], 76⟩, ⟨11, 77, [], 77⟩, ⟨11, 78, [77], 77⟩, ⟨11, 79, [78, 77], 77⟩, ⟨44, 88, [], 88⟩, ⟨11, 89, [88], 88⟩, ⟨11, 90, [101], 101⟩, ⟨11, 101, [], 101⟩]⟩

/-- The solution is legal, encloses the horse, scores 45, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 45) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 45 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_03
