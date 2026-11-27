import EncloseHorseVerified.Solver
import EncloseHorseVerified.Bounds

/-!
# Flow certificates of optimality

A certificate is a small branch tree whose leaves carry *weighted escape routes*.
Fix λ = num / den ≥ 0. A route starts at the horse or at a positive cell, moves
like the horse (orthogonal steps and portals, never water), and stops anywhere.
The checker recomputes three kinds of load and compares them with capacities:

* routes starting at a cell `c ≠ horse` carry at most `den · max(points c, 0)`,
  and nothing if `c` is unreachable past the branch's forced walls;
* routes stopping at an interior cell `c` carry at most `den · max(-points c, 0)`
  (so only bees absorb flow, while boundary cells absorb any amount);
* routes passing through a buildable grass cell carry at most `num` in total.

For any admissible wall set `W` with region `S`, each route pays at a cut: it starts
outside `S`, stops at a bee inside `S`, or crosses into a wall of `W`. Summing gives

  `den · score W ≤ den · P + num · (budget - |forced|) - total`,

where `P` is the positive value still reachable. If that is below `den · (T + 1)`,
no completion beats `T`. Nothing about the producer of a certificate is trusted.
-/

namespace EncloseHorse.Flow

/-! ## Generic finite-sum facts over `Int` -/

section Sums
variable {α β : Type}

theorem sum_map_nonneg {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem le_sum_map_of_mem {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x)
    {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hl : 0 ≤ (l.map f).sum := sum_map_nonneg (fun x hx => h x (List.mem_cons_of_mem b hx))
    rcases List.mem_cons.mp ha with hab | hal
    · subst hab; omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem b hx)) hal
      have := h b List.mem_cons_self
      omega

theorem sum_map_le_sum_map {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_map_add (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sum_map_ite_const (l : List α) (p : Prop) [Decidable p] (f : α → Int) :
    (l.map fun x => if p then f x else 0).sum = if p then (l.map f).sum else 0 := by
  by_cases hp : p
  · simp [hp]
  · simp only [hp, ↓reduceIte, sum_map_zero]

theorem sum_comm (L : List α) (R : List β) (f : β → α → Int) :
    (L.map fun c => (R.map fun r => f r c).sum).sum =
      (R.map fun r => (L.map fun c => f r c).sum).sum := by
  induction R with
  | nil => simp [sum_map_zero]
  | cons r R ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add L (fun c => f r c) (fun c => (R.map fun r => f r c).sum), ih]

theorem sum_map_mul_const (l : List α) (k : Int) :
    (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_add, Int.mul_add]
    omega

theorem sum_ite_eq_self [DecidableEq α] {L : List α} (hL : L.Nodup) {x : α} (hx : x ∈ L)
    (f : α → Int) : (L.map fun c => if c = x then f c else 0).sum = f x := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hax : a = x
    · subst hax
      have h0 : (L.map fun c => if c = a then f c else 0) = L.map fun _ => (0 : Int) := by
        apply List.map_congr_left
        intro c hc
        have : c ≠ a := fun h => ha (h ▸ hc)
        simp [this]
      rw [h0, sum_map_zero]
      simp
    · have hxL : x ∈ L := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hax
        · exact h
      simp [hax, ih hL hxL]

theorem sum_indicator [DecidableEq α] {L X : List α} (hL : L.Nodup) (hX : X.Nodup)
    (hs : X ⊆ L) (f : α → Int) :
    (L.map fun c => if c ∈ X then f c else 0).sum = (X.map f).sum := by
  induction X with
  | nil => simp [sum_map_zero]
  | cons x X ih =>
    obtain ⟨hx, hX⟩ := List.nodup_cons.mp hX
    have hsplit : (L.map fun c => if c ∈ x :: X then f c else 0) =
        (L.map fun c => (if c = x then f c else 0) + (if c ∈ X then f c else 0)) := by
      apply List.map_congr_left
      intro c _
      by_cases hcx : c = x
      · subst hcx; simp [hx]
      · simp [hcx]
    rw [hsplit, sum_map_add, sum_ite_eq_self hL (hs List.mem_cons_self),
      ih hX (fun y hy => hs (List.mem_cons_of_mem x hy))]
    simp

theorem sum_ite_const_eq_mul (l : List α) (p : α → Prop) [DecidablePred p] (k : Int) :
    (l.map fun x => if p x then k else 0).sum = k * (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a
    · simp only [List.map_cons, List.sum_cons, hp, ↓reduceIte, ih, List.filter_cons, decide_true,
        List.length_cons, Int.natCast_add, Int.mul_add]
      omega
    · simp only [List.map_cons, List.sum_cons, hp, ↓reduceIte, ih, List.filter_cons, decide_false,
        Bool.false_eq_true]
      omega

theorem sum_map_mul_left (l : List α) (k : Int) (f : α → Int) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

end Sums

/-! ## Certificates and the checker -/

/-- A weighted escape route: `amount` units from `start` along `rest`. -/
structure Route where
  amount : Nat
  start : Nat
  rest : List Nat
  /-- Claimed last cell; the checker verifies it once per route. -/
  stop : Nat
  deriving Repr, Inhabited

/-- One Lagrangian flow bound, with λ = num / den. -/
structure Leaf where
  num : Nat
  den : Nat
  routes : List Route
  deriving Repr, Inhabited

/-- A branch tree: `split c wall open` cases on whether grass cell `c` is a wall. -/
inductive Cert where
  | over : Cert
  | leaf : Leaf → Cert
  | split : Nat → Cert → Cert → Cert
  deriving Repr, Inhabited

def lastOf : Nat → List Nat → Nat
  | x, [] => x
  | _, y :: ys => lastOf y ys

/-- Every step is a legal horse move once the forced walls `M` are in place. -/
def chainOK (b : Board) (M : Placement) : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: ys => b.edge M x y && chainOK b M y ys

def Route.finish (r : Route) : Nat := lastOf r.start r.rest

def srcLoad (rs : List Route) (c : Nat) : Int :=
  (rs.map fun r => if r.start = c then (r.amount : Int) else 0).sum

def snkLoad (rs : List Route) (c : Nat) : Int :=
  (rs.map fun r => if r.stop = c then (r.amount : Int) else 0).sum

def nodeLoad (rs : List Route) (c : Nat) : Int :=
  (rs.map fun r => (r.amount : Int) * (r.rest.count c : Int)).sum

def total (rs : List Route) : Int :=
  (rs.map fun r => (r.amount : Int)).sum

def pos (b : Board) (c : Nat) : Int := max (b.tileAt c).points 0
def neg (b : Board) (c : Nat) : Int := max (-(b.tileAt c).points) 0

/-- Positive value of the cells still reachable past the forced walls. -/
def liveValue (b : Board) (live : List Nat) : Int :=
  (b.cells.map fun c => if c ∈ live then pos b c else 0).sum

/-- Capacity checks at one cell. -/
def cellOK (b : Board) (M F live : List Nat) (l : Leaf) (c : Nat) : Bool :=
  (c == b.horse || decide (srcLoad l.routes c ≤ if c ∈ live then l.den * pos b c else 0)) &&
  (b.onEdge c || decide (snkLoad l.routes c ≤ l.den * neg b c)) &&
  (b.tileAt c != .grass || decide (c ∈ F) || decide (c ∈ M) ||
    decide (nodeLoad l.routes c ≤ l.num))

def checkLeafWith (b : Board) (M F : Placement) (T : Int) (l : Leaf) (live : List Nat) : Bool :=
  decide (0 < l.den) &&
  l.routes.all (fun r => decide (r.start < b.size) && chainOK b M r.start r.rest &&
    decide (r.finish = r.stop)) &&
  b.cells.all (cellOK b M F live l) &&
  decide ((l.den : Int) * liveValue b live + (l.num : Int) * ((b.budget : Int) - M.length) <
    l.den * (T + 1) + total l.routes)

def checkLeaf (b : Board) (M F : Placement) (T : Int) (l : Leaf) : Bool :=
  checkLeafWith b M F T l (reach b M)

/-- `M`: grass cells forced to be walls; `F`: grass cells forced to stay open. -/
def checkTree (b : Board) (T : Int) : Placement → Placement → Cert → Bool
  | M, _, .over => decide (b.budget < M.length)
  | M, F, .leaf l => checkLeaf b M F T l
  | M, F, .split c w o =>
    decide (c ∈ b.candidates) && !decide (c ∈ M) &&
      checkTree b T (c :: M) F w && checkTree b T M (c :: F) o

/-- The complete claim: `walls` is a legal enclosure scoring `T`, and nothing beats `T`. -/
def certify (b : Board) (walls : Placement) (T : Int) (cert : Cert) : Bool :=
  decide (admissible b walls) && decide (score b walls = T) && checkTree b T [] [] cert


/-! ## Facts about the game -/

theorem tile_beq_eq : ∀ (a b : Tile), (a == b) = decide (a = b) := by
  intro a b
  cases a <;> cases b <;> first | rfl |
    (simp only [BEq.beq]; unfold instBEqTile.beq; rename_i x y; by_cases h : x = y <;> simp [h])

instance : LawfulBEq Tile where
  eq_of_beq {a b} h := by rw [tile_beq_eq] at h; simpa using h
  rfl {a} := by rw [tile_beq_eq]; simp

variable {b : Board}

theorem tileAt_horse (h : b.horse < b.size) : b.tileAt b.horse = .horse := by
  unfold Board.horse at h ⊢
  cases hf : b.cells.find? (fun i => b.tileAt i == .horse) with
  | none =>
    rw [hf] at h
    simp at h
  | some v =>
    have := List.find?_some hf
    simpa using this

theorem tile_of_mem_candidates {c : Nat} (h : c ∈ b.candidates) : b.tileAt c = .grass := by
  unfold Board.candidates at h
  simpa using (List.mem_filter.mp h).2

theorem lt_of_mem_candidates {c : Nat} (h : c ∈ b.candidates) : c < b.size := by
  unfold Board.candidates Board.cells at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem openCell_lt {W : Placement} {v : Nat} (h : b.openCell W v = true) : v < b.size := by
  simp only [Board.openCell, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem not_mem_of_openCell {W : Placement} {v : Nat} (h : b.openCell W v = true) : v ∉ W := by
  simp only [Board.openCell, Bool.and_eq_true, Bool.not_eq_true'] at h
  simpa [List.contains_eq_mem] using h.2

theorem horse_mem_reach (W : Placement) : b.horse ∈ reach b W :=
  (mem_reach_iff b W b.horse).mpr .refl

theorem mem_reach_cases {W : Placement} {v : Nat} (hv : v ∈ reach b W) :
    v = b.horse ∨ b.openCell W v = true := by
  have hp := (mem_reach_iff b W v).mp hv
  cases hp with
  | refl => exact Or.inl rfl
  | step _ he =>
    simp only [Board.edge, Bool.and_eq_true] at he
    exact Or.inr he.1.2

theorem openCell_horse {W : Placement} (hW : legal b W) (hh : b.horse < b.size) :
    b.openCell W b.horse = true := by
  have ht := tileAt_horse hh
  have hn : b.horse ∉ W := by
    intro hm
    have := tile_of_mem_candidates (hW.1.subset hm)
    rw [ht] at this
    cases this
  simp only [Board.openCell, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨hh, ?_⟩, ?_⟩
  · rw [ht]; decide
  · simpa [List.contains_eq_mem] using hn

theorem openCell_of_mem_reach {W : Placement} (hW : legal b W) (hh : b.horse < b.size)
    {v : Nat} (hv : v ∈ reach b W) : b.openCell W v = true := by
  rcases mem_reach_cases hv with h | h
  · subst h; exact openCell_horse hW hh
  · exact h

theorem lt_of_mem_reach {W : Placement} (hh : b.horse < b.size) {v : Nat}
    (hv : v ∈ reach b W) : v < b.size := by
  rcases mem_reach_cases hv with h | h
  · subst h; exact hh
  · exact openCell_lt h

/-- A forced-wall move into a non-wall cell stays inside the region. -/
theorem step_mem {W M : Placement} (hW : legal b W) (hh : b.horse < b.size) {x y : Nat}
    (hx : x ∈ reach b W) (he : b.edge M x y = true) (hy : y ∉ W) : y ∈ reach b W := by
  have hox := openCell_of_mem_reach hW hh hx
  simp only [Board.edge, Bool.and_eq_true] at he
  have hoy : b.openCell W y = true := by
    have h := he.1.2
    simp only [Board.openCell, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    simpa [List.contains_eq_mem] using hy
  have hp := (mem_reach_iff b W x).mp hx
  apply (mem_reach_iff b W y).mpr
  refine .step hp ?_
  simp only [Board.edge, Bool.and_eq_true]
  exact ⟨⟨hox, hoy⟩, he.2⟩

theorem chain_open {M : Placement} : ∀ {x : Nat} {ys : List Nat},
    chainOK b M x ys = true → ∀ y ∈ ys, b.openCell M y = true
  | _, [], _ => by simp
  | x, y :: ys, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    intro z hz
    rcases List.mem_cons.mp hz with hzy | hz
    · subst hzy
      have := h.1
      simp only [Board.edge, Bool.and_eq_true] at this
      exact this.1.2
    · exact chain_open h.2 z hz

/-- A route that leaves the region must enter a wall. -/
theorem crossing {W M : Placement} (hW : legal b W) (hh : b.horse < b.size) :
    ∀ {x : Nat} {ys : List Nat}, chainOK b M x ys = true → x ∈ reach b W →
      lastOf x ys ∉ reach b W → ∃ y ∈ ys, y ∈ W
  | x, [], _, hx, hl => absurd hx hl
  | x, y :: ys, h, hx, hl => by
    simp only [chainOK, Bool.and_eq_true] at h
    by_cases hy : y ∈ W
    · exact ⟨y, List.mem_cons_self, hy⟩
    · have hyS := step_mem hW hh hx h.1 hy
      obtain ⟨z, hz, hzW⟩ := crossing hW hh h.2 hyS hl
      exact ⟨z, List.mem_cons_of_mem y hz, hzW⟩


/-! ## Soundness of one flow leaf -/

/-- How a route pays for itself against region `S` and walls `W`. -/
def charge (S W M : List Nat) (r : Route) (c : Nat) : Int :=
  (if c ∉ S then (if r.start = c then (r.amount : Int) else 0) else 0) +
  (if c ∈ S then (if r.stop = c then (r.amount : Int) else 0) else 0) +
  (if c ∈ W ∧ c ∉ M then (r.amount : Int) * (r.rest.count c : Int) else 0)

theorem ite_nn {p : Prop} [Decidable p] {a : Int} (h : 0 ≤ a) : 0 ≤ (if p then a else 0) := by
  by_cases hp : p <;> simp [hp, h]

theorem charge_nonneg (S W M : List Nat) (r : Route) (c : Nat) : 0 ≤ charge S W M r c := by
  unfold charge
  have h1 : (0 : Int) ≤ r.amount := Int.natCast_nonneg _
  have h2 : (0 : Int) ≤ r.amount * (r.rest.count c : Int) :=
    Int.mul_nonneg h1 (Int.natCast_nonneg _)
  have a1 := @ite_nn (c ∉ S) _ _ (@ite_nn (r.start = c) _ _ h1)
  have a2 := @ite_nn (c ∈ S) _ _ (@ite_nn (r.stop = c) _ _ h1)
  have a3 := @ite_nn (c ∈ W ∧ c ∉ M) _ _ h2
  omega

theorem charge_sum (S W M : List Nat) (rs : List Route) (c : Nat) :
    (rs.map fun r => charge S W M r c).sum =
      (if c ∉ S then srcLoad rs c else 0) + (if c ∈ S then snkLoad rs c else 0) +
      (if c ∈ W ∧ c ∉ M then nodeLoad rs c else 0) := by
  unfold charge srcLoad snkLoad nodeLoad
  rw [sum_map_add, sum_map_add, sum_map_ite_const, sum_map_ite_const, sum_map_ite_const]

/-- Every valid route is paid for by at least its own amount. -/
theorem route_paid {W M : Placement} (hW : legal b W) (hh : b.horse < b.size)
    {r : Route} (hs : r.start < b.size) (hch : chainOK b M r.start r.rest = true)
    (hstop : r.finish = r.stop) :
    (r.amount : Int) ≤ (b.cells.map (charge (reach b W) W M r)).sum := by
  have hnn : ∀ c ∈ b.cells, 0 ≤ charge (reach b W) W M r c :=
    fun c _ => charge_nonneg _ _ _ _ _
  have ha : (0 : Int) ≤ r.amount := Int.natCast_nonneg _
  have parts : ∀ c, 0 ≤ (if c ∉ reach b W then (if r.start = c then (r.amount : Int) else 0) else 0) ∧
      0 ≤ (if c ∈ reach b W then (if r.stop = c then (r.amount : Int) else 0) else 0) ∧
      0 ≤ (if c ∈ W ∧ c ∉ M then (r.amount : Int) * (r.rest.count c : Int) else 0) := fun c =>
    ⟨ite_nn (ite_nn ha), ite_nn (ite_nn ha), ite_nn (Int.mul_nonneg ha (Int.natCast_nonneg _))⟩
  by_cases hS : r.start ∈ reach b W
  · by_cases hf : r.finish ∈ reach b W
    · have hmem : r.finish ∈ b.cells := List.mem_range.mpr (lt_of_mem_reach hh hf)
      refine Int.le_trans ?_ (le_sum_map_of_mem hnn hmem)
      have hb : (if r.finish ∈ reach b W then
          (if r.stop = r.finish then (r.amount : Int) else 0) else 0) = r.amount := by
        rw [hstop] at hf ⊢
        simp [hf]
      have := parts r.finish
      unfold charge
      omega
    · obtain ⟨y, hy, hyW⟩ := crossing hW hh hch hS hf
      have hoy := chain_open hch y hy
      have hyM := not_mem_of_openCell hoy
      have hmem : y ∈ b.cells := List.mem_range.mpr (openCell_lt hoy)
      refine Int.le_trans ?_ (le_sum_map_of_mem hnn hmem)
      have hcnt : 0 < r.rest.count y := List.count_pos_iff.mpr hy
      have hmul : (r.amount : Int) ≤ (r.amount : Int) * (r.rest.count y : Int) := by
        have : (r.amount : Nat) ≤ r.amount * r.rest.count y := Nat.le_mul_of_pos_right _ hcnt
        exact_mod_cast this
      have hc : (if y ∈ W ∧ y ∉ M then (r.amount : Int) * (r.rest.count y : Int) else 0) =
          (r.amount : Int) * (r.rest.count y : Int) := by simp [hyW, hyM]
      have := parts y
      unfold charge
      omega
  · have hmem : r.start ∈ b.cells := List.mem_range.mpr hs
    refine Int.le_trans ?_ (le_sum_map_of_mem hnn hmem)
    have ha' : (if r.start ∉ reach b W then
        (if r.start = r.start then (r.amount : Int) else 0) else 0) = r.amount := by simp [hS]
    have := parts r.start
    unfold charge
    omega

theorem score_split {W : Placement} (hen : enclosed b W = true) :
    score b W = ((reach b W).map (pos b)).sum - ((reach b W).map (neg b)).sum := by
  unfold score
  simp only [hen, ↓reduceIte]
  have : ((reach b W).map (pos b)) = (reach b W).map (fun c => (b.tileAt c).points + neg b c) := by
    apply List.map_congr_left
    intro c _
    unfold pos neg
    omega
  rw [this, sum_map_add]
  omega

theorem walls_count {W M : Placement} (hW : legal b W) (hM : M.Nodup) (hMW : M ⊆ W) :
    (b.cells.filter (fun c => c ∈ W ∧ c ∉ M)).length + M.length ≤ b.budget := by
  have hn : (b.cells.filter (fun c => c ∈ W ∧ c ∉ M) ++ M).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.filter _ List.nodup_range, hM, ?_⟩
    intro a ha c hc hac
    subst hac
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2.2 hc
  have hs : (b.cells.filter (fun c => c ∈ W ∧ c ∉ M) ++ M) ⊆ W := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2.1
    · exact hMW hx
  have hl := nodup_length_le_of_subset _ _ hn hs
  have hw := hW.2
  rw [List.length_append] at hl
  omega

/-- A checked leaf bounds the score of every admissible completion of its branch. -/
theorem leaf_sound {M F : Placement} {T : Int} {l : Leaf}
    (hc : checkLeaf b M F T l = true) (hM : M.Nodup) {W : Placement}
    (hW : admissible b W) (hMW : M ⊆ W) (hF : ∀ f ∈ F, f ∉ W) : score b W ≤ T := by
  unfold checkLeaf checkLeafWith at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hden, hroutes⟩, hcells⟩, hbound⟩ := hc
  obtain ⟨hh, hedge⟩ := (enclosed_iff b W).mp hW.2
  have hSedge : ∀ c ∈ reach b W, b.onEdge c = false :=
    fun c hc => hedge c ((mem_reach_iff b W c).mp hc)
  have hSl : reach b W ⊆ reach b M := reach_antitone b hMW
  have hhS := horse_mem_reach (b := b) W
  have hScells : reach b W ⊆ b.cells := fun c hc => List.mem_range.mpr (lt_of_mem_reach hh hc)
  have hcellsN : b.cells.Nodup := List.nodup_range
  -- Step 1: total flow is paid by charges.
  have h1 : total l.routes ≤
      (l.routes.map fun r => (b.cells.map (charge (reach b W) W M r)).sum).sum := by
    apply sum_map_le_sum_map
    intro r hr
    have := hroutes r hr
    exact route_paid hW.1 hh this.1.1 this.1.2 this.2
  rw [← sum_comm] at h1
  simp only [charge_sum] at h1
  -- Step 2: capacities, cell by cell.
  let cap : Nat → Int := fun c =>
    (if c ∉ reach b W then (if c ∈ reach b M then (l.den : Int) * pos b c else 0) else 0) +
    (if c ∈ reach b W then (l.den : Int) * neg b c else 0) +
    (if c ∈ W ∧ c ∉ M then (l.num : Int) else 0)
  have h2 : (b.cells.map fun c =>
      (if c ∉ reach b W then srcLoad l.routes c else 0) +
      (if c ∈ reach b W then snkLoad l.routes c else 0) +
      (if c ∈ W ∧ c ∉ M then nodeLoad l.routes c else 0)).sum ≤ (b.cells.map cap).sum := by
    apply sum_map_le_sum_map
    intro c hcm
    have hok := hcells c hcm
    unfold cellOK at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hsrc, hsnk⟩, hnode⟩ := hok
    have e1 : (if c ∉ reach b W then srcLoad l.routes c else 0) ≤
        (if c ∉ reach b W then (if c ∈ reach b M then (l.den : Int) * pos b c else 0) else 0) := by
      by_cases hcS : c ∈ reach b W
      · simp [hcS]
      · have hne : c ≠ b.horse := fun h => hcS (h ▸ hhS)
        simp only [hcS, not_false_eq_true, ↓reduceIte]
        rcases hsrc with h | h
        · exact absurd h hne
        · exact h
    have e2 : (if c ∈ reach b W then snkLoad l.routes c else 0) ≤
        (if c ∈ reach b W then (l.den : Int) * neg b c else 0) := by
      by_cases hcS : c ∈ reach b W
      · simp only [hcS, ↓reduceIte]
        rcases hsnk with h | h
        · rw [hSedge c hcS] at h; cases h
        · exact h
      · simp [hcS]
    have e3 : (if c ∈ W ∧ c ∉ M then nodeLoad l.routes c else 0) ≤
        (if c ∈ W ∧ c ∉ M then (l.num : Int) else 0) := by
      by_cases hw : c ∈ W ∧ c ∉ M
      · simp only [hw, not_false_eq_true, and_self, ↓reduceIte]
        have hg := tile_of_mem_candidates (hW.1.1.subset hw.1)
        have hcF : c ∉ F := fun h => hF c h hw.1
        rcases hnode with ((h | h) | h) | h
        · exact absurd hg h
        · exact absurd h hcF
        · exact absurd h hw.2
        · exact h
      · simp [hw]
    show _ ≤ cap c
    simp only [cap]
    omega
  -- Step 3: evaluate the capacity sum.
  have hA : (b.cells.map cap).sum =
      (b.cells.map fun c =>
        (if c ∉ reach b W then (if c ∈ reach b M then (l.den : Int) * pos b c else 0) else 0)).sum +
      (b.cells.map fun c => if c ∈ reach b W then (l.den : Int) * neg b c else 0).sum +
      (b.cells.map fun c => if c ∈ W ∧ c ∉ M then (l.num : Int) else 0).sum := by
    simp only [cap]
    rw [sum_map_add, sum_map_add]
  have hlive : (l.den : Int) * liveValue b (reach b M) =
      (b.cells.map fun c =>
        (if c ∉ reach b W then (if c ∈ reach b M then (l.den : Int) * pos b c else 0) else 0)).sum +
      (l.den : Int) * ((reach b W).map (pos b)).sum := by
    unfold liveValue
    rw [← sum_map_mul_left, ← sum_map_mul_left,
      ← sum_indicator hcellsN (reach_nodup b W) hScells, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro c _
    by_cases hcS : c ∈ reach b W
    · have := hSl hcS
      simp [hcS, this]
    · by_cases hcl : c ∈ reach b M <;> simp [hcS, hcl]
  have hneg : (b.cells.map fun c => if c ∈ reach b W then (l.den : Int) * neg b c else 0).sum =
      (l.den : Int) * ((reach b W).map (neg b)).sum := by
    rw [sum_indicator hcellsN (reach_nodup b W) hScells, sum_map_mul_left]
  have hwalls : (b.cells.map fun c => if c ∈ W ∧ c ∉ M then (l.num : Int) else 0).sum ≤
      (l.num : Int) * ((b.budget : Int) - M.length) := by
    rw [sum_ite_const_eq_mul]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    have := walls_count hW.1 hM hMW
    omega
  -- Step 4: combine.
  have hsc := score_split hW.2
  have hmul : (l.den : Int) * score b W =
      (l.den : Int) * ((reach b W).map (pos b)).sum - (l.den : Int) * ((reach b W).map (neg b)).sum := by
    rw [hsc, Int.mul_sub]
  have hlt : (l.den : Int) * score b W < (l.den : Int) * (T + 1) := by omega
  have := Int.lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
  omega

/-! ## Soundness of the branch tree and the final theorem -/

theorem tree_sound {T : Int} : ∀ (cert : Cert) (M F : Placement),
    checkTree b T M F cert = true → M.Nodup → ∀ W, admissible b W → M ⊆ W →
      (∀ f ∈ F, f ∉ W) → score b W ≤ T
  | .over, M, F, hc, hM, W, hW, hMW, _ => by
    simp only [checkTree, decide_eq_true_eq] at hc
    have hl := nodup_length_le_of_subset M W hM hMW
    have hb := hW.1.2
    omega
  | .leaf l, M, F, hc, hM, W, hW, hMW, hF => leaf_sound hc hM hW hMW hF
  | .split c w o, M, F, hc, hM, W, hW, hMW, hF => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hc
    obtain ⟨⟨⟨_, hcM⟩, hw⟩, ho⟩ := hc
    by_cases hcW : c ∈ W
    · apply tree_sound w (c :: M) F hw (List.nodup_cons.mpr ⟨hcM, hM⟩) W hW _ hF
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hcW
      · exact hMW h
    · apply tree_sound o M (c :: F) ho hM W hW hMW
      intro f hf
      rcases List.mem_cons.mp hf with h | h
      · exact h ▸ hcW
      · exact hF f h

/-- An accepted certificate proves global optimality against the game's own rules. -/
theorem optimal_of_certify {walls : Placement} {T : Int} {cert : Cert}
    (h : certify b walls T cert = true) : Optimal b walls := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hs⟩, ht⟩ := h
  refine ⟨ha, fun other ho => ?_⟩
  rw [hs]
  exact tree_sound cert [] [] ht List.nodup_nil other ho (List.nil_subset _) (by simp)

end EncloseHorse.Flow
