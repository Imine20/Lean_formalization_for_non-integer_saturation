import FractionalDimension.Covering
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The actual complete fractional carrier cell-intersection graph

Sheet labels remain elements of an arbitrary underlying group H. An equivalence
with digit words supplies coordinates on those labels and never changes the
group multiplication. The congruence-group tower and its prefix-labeling witness
must later instantiate H and this equivalence; no cover estimate is assumed.
The gate and closure-intersection definitions are the manuscript's definitions.
-/

namespace FractionalDimension.CarrierGeometry

structure SubdivisionData where
  ratios : List ℕ
  three_le : ∀ j ∈ ratios, 3 ≤ j
  odd : ∀ j ∈ ratios, Odd j

def SubdivisionData.length (S : SubdivisionData) : ℕ := S.ratios.prod

theorem SubdivisionData.length_pos (S : SubdivisionData) : 0 < S.length := by
  have hprod : ∀ js : List ℕ, (∀ j ∈ js, 0 < j) → 0 < js.prod := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
      intro h
      simp only [List.prod_cons]
      exact Nat.mul_pos (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))
  exact hprod S.ratios (fun j hj => lt_of_lt_of_le (by norm_num) (S.three_le j hj))

theorem SubdivisionData.length_odd (S : SubdivisionData) : Odd S.length := by
  have hprod : ∀ js : List ℕ, (∀ j ∈ js, Odd j) → Odd js.prod := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
      intro h
      simp only [List.prod_cons]
      exact (h j (by simp)).mul (ih (fun k hk => h k (by simp [hk])))
  exact hprod S.ratios S.odd

/-- The suffix product is the manuscript scale q_i=L/J_i, without division. -/
def suffixScale (js : List ℕ) (i : ℕ) : ℕ := (js.drop i).prod

/-- The arithmetic wall condition q_(i+1)|t and not q_i|t. -/
def GateAt (js : List ℕ) (i : Fin js.length) (t : ℕ) : Prop :=
  suffixScale js (i.val + 1) ∣ t ∧ ¬ suffixScale js i.val ∣ t

theorem suffixScale_dvd {js : List ℕ} {i j : ℕ} (hij : i ≤ j) :
    suffixScale js j ∣ suffixScale js i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  refine ⟨((js.drop i).take k).prod, ?_⟩
  simpa only [suffixScale, List.drop_drop, Nat.add_comm, Nat.mul_comm] using
    (List.prod_take_mul_prod_drop (js.drop i) k).symm

/-- A coordinate licenses at most one digit order. -/
theorem gate_order_unique {js : List ℕ} {i j : Fin js.length} {t : ℕ}
    (hi : GateAt js i t) (hj : GateAt js j t) : i = j := by
  by_contra hne
  have hneval : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hneval with hlt | hgt
  · exact hj.2 ((suffixScale_dvd (Nat.succ_le_iff.mpr hlt)).trans hi.1)
  · exact hi.2 ((suffixScale_dvd (Nat.succ_le_iff.mpr hgt)).trans hj.1)

theorem no_gate_at_zero (js : List ℕ) (i : Fin js.length) : ¬ GateAt js i 0 := by
  intro h
  exact h.2 (dvd_zero _)

theorem no_gate_at_length (js : List ℕ) (i : Fin js.length) :
    ¬ GateAt js i js.prod := by
  intro h
  apply h.2
  simpa only [suffixScale, List.drop_zero] using
    (suffixScale_dvd (js := js) (Nat.zero_le i.val))

noncomputable def activeOrders (js : List ℕ) (X Y : ℕ) : Finset (Fin js.length) := by
  classical
  exact Finset.univ.filter (fun i => GateAt js i X ∨ GateAt js i Y)

/-- At a carrier corner at most the vertical and horizontal gate orders are active. -/
theorem active_orders_card_le_two (js : List ℕ) (X Y : ℕ) :
    (activeOrders js X Y).card ≤ 2 := by
  classical
  change (Finset.univ.filter (fun i : Fin js.length => GateAt js i X ∨ GateAt js i Y)).card ≤ 2
  let A := Finset.univ.filter (fun i : Fin js.length => GateAt js i X)
  let B := Finset.univ.filter (fun i : Fin js.length => GateAt js i Y)
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    exact gate_order_unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hB : B.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    exact gate_order_unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have heq : Finset.univ.filter (fun i : Fin js.length => GateAt js i X ∨ GateAt js i Y) = A ∪ B := by
    ext i
    simp [A, B]
  rw [heq]
  have hcard := Finset.card_union_le A B
  omega

abbrev DigitWord (b m : ℕ) := Fin m → Fin b

/-- Equality in the actual quotient carrier at one fixed coordinate corner. -/
def SheetCompatible {H : Type*} {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) (g h : H) (X Y : ℕ) : Prop :=
  ∀ i : Fin js.length, ¬ GateAt js i X → ¬ GateAt js i Y → encode g i = encode h i

theorem sheetCompatible_refl {H : Type*} {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) :
    SheetCompatible js encode g g X Y := by
  intro i _ _
  rfl

theorem sheetCompatible_symm {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {g h : H} {X Y : ℕ}
    (hcompat : SheetCompatible js encode g h X Y) : SheetCompatible js encode h g X Y := by
  intro i hx hy
  exact (hcompat i hx hy).symm

theorem sheetCompatible_trans {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {g h k : H} {X Y : ℕ}
    (hgh : SheetCompatible js encode g h X Y)
    (hhk : SheetCompatible js encode h k X Y) : SheetCompatible js encode g k X Y := by
  intro i hx hy
  exact (hgh i hx hy).trans (hhk i hx hy)

/-- Coarse square interiors retain their original group sheet labels. -/
@[ext] structure Cell (H : Type*) (L : ℕ) where
  sheet : H
  x : Fin L
  y : Fin L
  deriving DecidableEq, Fintype

def cellEquivProduct (H : Type*) (L : ℕ) : Cell H L ≃ H × Fin L × Fin L where
  toFun c := (c.sheet, c.x, c.y)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨g, x, y⟩; rfl

theorem cell_card (H : Type*) [Fintype H] (L : ℕ) :
    Fintype.card (Cell H L) = Fintype.card H * L ^ 2 := by
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_congr (cellEquivProduct H L)

/-- A corner of the unit square with lower-left coordinate (x,y). -/
def CornerOf {H : Type*} {L : ℕ} (c : Cell H L) (X Y : ℕ) : Prop :=
  c.x.val ≤ X ∧ X ≤ c.x.val + 1 ∧ c.y.val ≤ Y ∧ Y ≤ c.y.val + 1

/-- Exact complete cell-closure-intersection graph of the fractional carrier. -/
def cellGraph {H : Type*} {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) : SimpleGraph (Cell H js.prod) where
  Adj c d := c ≠ d ∧ ∃ X Y : ℕ,
    CornerOf c X Y ∧ CornerOf d X Y ∧ SheetCompatible js encode c.sheet d.sheet X Y
  symm := by
    constructor
    rintro c d ⟨hne, X, Y, hc, hd, hcompat⟩
    exact ⟨hne.symm, X, Y, hd, hc, sheetCompatible_symm hcompat⟩
  loopless := by
    constructor
    intro c h
    exact h.1 rfl

def CoordinateBound {H : Type*} {L : ℕ} (c d : Cell H L) (R : ℕ) : Prop :=
  c.x.val ≤ d.x.val + R ∧ d.x.val ≤ c.x.val + R ∧
    c.y.val ≤ d.y.val + R ∧ d.y.val ≤ c.y.val + R

/-- Every actual cell-intersection edge changes either coordinate by at most one. -/
theorem adjacent_coordinate_bound {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (h : (cellGraph js encode).Adj c d) : CoordinateBound c d 1 := by
  obtain ⟨_, X, Y, hc, hd, _⟩ := h
  dsimp [CornerOf] at hc hd
  dsimp [CoordinateBound]
  omega

/-- On one original sheet the exact graph contains every common-corner grid edge. -/
theorem same_sheet_corner_adjacent {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (hne : c ≠ d) (hsheet : c.sheet = d.sheet) (X Y : ℕ)
    (hc : CornerOf c X Y) (hd : CornerOf d X Y) : (cellGraph js encode).Adj c d := by
  refine ⟨hne, X, Y, hc, hd, ?_⟩
  intro i _ _
  rw [hsheet]

/-- Conversely, all distinct same-sheet cells at coordinate distance at most
one share a genuine corner and hence are adjacent. -/
theorem same_sheet_near_adjacent {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (hne : c ≠ d) (hsheet : c.sheet = d.sheet) (hbound : CoordinateBound c d 1) :
    (cellGraph js encode).Adj c d := by
  apply same_sheet_corner_adjacent hne hsheet (max c.x.val d.x.val) (max c.y.val d.y.val)
  · dsimp [CornerOf, CoordinateBound] at *
    omega
  · dsimp [CornerOf, CoordinateBound] at *
    omega

/-- Coordinate projection is 1-Lipschitz along every actual carrier-cell walk. -/
theorem walk_coordinate_bound {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) : CoordinateBound c d p.length := by
  induction p with
  | nil => simp [CoordinateBound]
  | @cons c d e h p ih =>
    have hstep := adjacent_coordinate_bound h
    dsimp [CoordinateBound] at hstep ih ⊢
    omega

/-- The graph-distance version requires actual reachability, so disconnected
zero-distance conventions cannot invalidate the coordinate statement. -/
theorem reachable_distance_coordinate_bound {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (hreach : (cellGraph js encode).Reachable c d) :
    CoordinateBound c d ((cellGraph js encode).dist c d) := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  simpa only [hp] using walk_coordinate_bound p

/-- Every coordinate not divisible by the full side length has some gate order. -/
theorem exists_gate_of_not_dvd (js : List ℕ) (t : ℕ) (hnot : ¬ js.prod ∣ t) :
    ∃ i : Fin js.length, GateAt js i t := by
  induction js with
  | nil => exact (hnot (by simp)).elim
  | cons j js ih =>
    by_cases htail : js.prod ∣ t
    · refine ⟨⟨0, by simp⟩, ?_⟩
      exact ⟨htail, hnot⟩
    · obtain ⟨i, hi⟩ := ih htail
      refine ⟨i.succ, ?_⟩
      simpa only [GateAt, suffixScale, Fin.val_succ, List.drop_succ_cons] using hi

/-- The original wormhole walls partition every interior integer coordinate. -/
theorem exists_unique_gate_of_interior (js : List ℕ) (t : ℕ)
    (ht : 0 < t) (hlt : t < js.prod) : ∃! i : Fin js.length, GateAt js i t := by
  obtain ⟨i, hi⟩ := exists_gate_of_not_dvd js t (Nat.not_dvd_of_pos_of_lt ht hlt)
  exact ⟨i, hi, fun j hj => gate_order_unique hj hi⟩

/-- Exact sheet count follows from the labeling bijection, without a group-law change. -/
theorem sheet_card_from_encoding {H : Type*} [Fintype H] {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) : Fintype.card H = b ^ js.length := by
  simpa only [DigitWord, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr encode

noncomputable def compatibleSheets {H : Type*} [Fintype H] {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) : Finset H := by
  classical
  exact Finset.univ.filter (fun h => SheetCompatible js encode g h X Y)

/-- Only the active digits can vary in a quotient vertex, yielding at most b²
original group sheets. This is proved by restriction to actual active digits. -/
theorem compatibleSheets_card_le {H : Type*} [Fintype H] {b : ℕ} (hb : 1 ≤ b)
    (js : List ℕ) (encode : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) :
    (compatibleSheets js encode g X Y).card ≤ b ^ 2 := by
  classical
  let T := activeOrders js X Y
  let f (h : H) : T → Fin b := fun i => encode h i.val
  have hinj : (compatibleSheets js encode g X Y : Set H).InjOn f := by
    intro h hh k hk heq
    apply encode.injective
    funext i
    by_cases hi : i ∈ T
    · exact congrFun heq ⟨i, hi⟩
    · have hnot : ¬ GateAt js i X ∧ ¬ GateAt js i Y := by
        simpa only [T, activeOrders, Finset.mem_filter, Finset.mem_univ, true_and, not_or] using hi
      have hgh : SheetCompatible js encode g h X Y := (Finset.mem_filter.mp hh).2
      have hgk : SheetCompatible js encode g k X Y := (Finset.mem_filter.mp hk).2
      exact (hgh i hnot.1 hnot.2).symm.trans (hgk i hnot.1 hnot.2)
  have hcard : (compatibleSheets js encode g X Y).card ≤ Fintype.card (T → Fin b) := by
    simpa only [Finset.card_univ] using
      (Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj)
  calc
    (compatibleSheets js encode g X Y).card ≤ Fintype.card (T → Fin b) := hcard
    _ = b ^ T.card := by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ ≤ b ^ 2 := pow_le_pow_right' hb (active_orders_card_le_two js X Y)

/-- A cell is free of one digit's wormhole walls on both coordinate axes. -/
def GateFreeCell {H : Type*} {L : ℕ} (js : List ℕ) (i : Fin js.length)
    (c : Cell H L) : Prop :=
  (∀ t, c.x.val ≤ t → t ≤ c.x.val + 1 → ¬ GateAt js i t) ∧
    (∀ t, c.y.val ≤ t → t ≤ c.y.val + 1 → ¬ GateAt js i t)

/-- An actual edge cannot change a digit unless one of its corner walls licenses it. -/
theorem adjacent_digit_eq_of_gate_free {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (h : (cellGraph js encode).Adj c d) (i : Fin js.length)
    (hfree : GateFreeCell js i c) : encode c.sheet i = encode d.sheet i := by
  obtain ⟨_, X, Y, hc, _, hcompat⟩ := h
  exact hcompat i (hfree.1 X hc.1 hc.2.1) (hfree.2 Y hc.2.2.1 hc.2.2.2)

/-- Digits remain equal along actual walks that encounter no wall of their order. -/
theorem walk_digit_eq_of_gate_free {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) (i : Fin js.length)
    (hfree : ∀ v ∈ p.support, GateFreeCell js i v) : encode c.sheet i = encode d.sheet i := by
  revert hfree
  induction p with
  | nil => intro _; rfl
  | @cons c d e h p ih =>
    intro hfree
    have hc : GateFreeCell js i c := hfree c (by simp)
    have htail : ∀ v ∈ p.support, GateFreeCell js i v := by
      intro v hv
      apply hfree v
      simp [hv]
    exact (adjacent_digit_eq_of_gate_free h i hc).trans (ih htail)

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.gate_order_unique
#print axioms FractionalDimension.CarrierGeometry.active_orders_card_le_two
#print axioms FractionalDimension.CarrierGeometry.cell_card
#print axioms FractionalDimension.CarrierGeometry.adjacent_coordinate_bound
#print axioms FractionalDimension.CarrierGeometry.same_sheet_near_adjacent
#print axioms FractionalDimension.CarrierGeometry.walk_coordinate_bound
#print axioms FractionalDimension.CarrierGeometry.reachable_distance_coordinate_bound

#print axioms FractionalDimension.CarrierGeometry.exists_unique_gate_of_interior
#print axioms FractionalDimension.CarrierGeometry.compatibleSheets_card_le
#print axioms FractionalDimension.CarrierGeometry.walk_digit_eq_of_gate_free
