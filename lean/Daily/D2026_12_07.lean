import Paddock.FlowCert

/-! Proof Paddock daily puzzle for 2026-12-07. -/
namespace Daily.D2026_12_07
open EncloseHorse EncloseHorse.Flow

/-- The puzzle. `~` water, `.` grass, `H` horse, `C` cherry, `G` apple, `S` bee, digits portals. -/
def puzzle : Board := Board.ofRows
  ["~~..~~~~~",
   "~....~~~~",
   "~.~..~~~~",
   "...~.~~~~",
   "....~~~~~",
   "~~~.S~~~~",
   "~~....~~~",
   "~~0.....~",
   "~~~..0H.~",
   "~~.C....."] 9

/-- The proposed optimal walls, as cell indices (row * width + column). -/
def solution : Placement := [2, 3, 27, 36, 75, 85, 86, 87, 88]

/-- Untrusted certificate data: a branch tree of weighted escape routes. -/
def certificate : Cert :=
  .leaf ⟨14, 5, [⟨5, 2, [], 2⟩, ⟨5, 3, [], 3⟩, ⟨5, 10, [11, 2], 2⟩, ⟨5, 11, [2], 2⟩, ⟨2, 12, [11, 2], 2⟩, ⟨5, 13, [12, 3], 3⟩, ⟨3, 19, [28, 27], 27⟩, ⟨2, 19, [10, 11, 2], 2⟩, ⟨4, 22, [21, 12, 3], 3⟩, ⟨5, 27, [], 27⟩, ⟨5, 28, [27], 27⟩, ⟨5, 29, [28, 27], 27⟩, ⟨5, 31, [22, 21, 12, 3], 3⟩, ⟨5, 36, [], 36⟩, ⟨5, 37, [36], 36⟩, ⟨5, 38, [37, 36], 36⟩, ⟨4, 39, [38, 37, 36], 36⟩, ⟨1, 39, [38, 37, 28, 27], 27⟩, ⟨5, 58, [49], 49⟩, ⟨5, 59, [58, 49], 49⟩, ⟨1, 70, [69, 68, 67, 58, 49], 49⟩, ⟨5, 75, [84], 84⟩, ⟨14, 78, [79, 88], 88⟩, ⟨14, 78, [77, 76, 85], 85⟩, ⟨14, 78, [77, 86], 86⟩, ⟨14, 78, [77, 65, 66, 75, 84], 84⟩, ⟨8, 78, [77, 65, 56, 57, 58, 49], 49⟩, ⟨1, 78, [77, 65, 56, 57, 48, 49], 49⟩, ⟨14, 78, [87], 87⟩, ⟨5, 83, [], 83⟩, ⟨20, 84, [], 84⟩, ⟨5, 85, [], 85⟩, ⟨5, 86, [], 86⟩, ⟨5, 87, [], 87⟩, ⟨5, 88, [], 88⟩, ⟨5, 89, [], 89⟩]⟩

/-- The solution is legal, encloses the horse, scores 24, and nothing scores more. -/
theorem solution_optimal : Optimal puzzle solution :=
  optimal_of_certify (T := 24) (cert := certificate) (by decide +kernel)

theorem solution_score : score puzzle solution = 24 := by decide +kernel

#print axioms solution_optimal

end Daily.D2026_12_07
