import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-! Exact finite independent-radius junction average, revised manuscript 880–898.
No metric or packing facts are assumed beyond the explicit center-overlap bound.
The sample space is the full function type `I → Fin R`. -/
namespace FractionalDimension.JunctionAverage

open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- The independent radius at a center. -/
def radius {R : ℕ} (ω : I → Fin R) (i : I) : ℕ := R + 1 + (ω i).val

/-- Exactly the three integer shell shifts in the revised construction. -/
def shifts : Finset ℤ := {-1, 0, 1}

/-- One ordered pair and one shell shift, on the actual product sample space. -/
def PairEvent (d : I → V → ℕ) {R : ℕ} (v : V) (i j : I) (δ : ℤ)
    (ω : I → Fin R) : Prop :=
  (d i v : ℤ) = (radius ω i : ℤ) + δ ∧ d j v = radius ω j

/-- The junction set; the first shell equality is in integers, including shift -1. -/
noncomputable def junction (d : I → V → ℕ) {R : ℕ} (ω : I → Fin R) : Finset V :=
  univ.filter fun v => ∃ i j, i ≠ j ∧ ∃ δ ∈ shifts, PairEvent d v i j δ ω

/-- Centers which can occur in a junction witness at `v`. -/
noncomputable def relevant (d : I → V → ℕ) (R : ℕ) (v : V) : Finset I :=
  univ.filter fun i => d i v ≤ 2 * R + 1

omit [Fintype V] [Fintype I] in
/-- Each pair event fixes both coordinates, even when it is empty. -/
theorem pairEvent_coordinates {d : I → V → ℕ} {R : ℕ} {v : V} {i j : I}
    {δ : ℤ} {ω η : I → Fin R} (hω : PairEvent d v i j δ ω)
    (hη : PairEvent d v i j δ η) : ω i = η i ∧ ω j = η j := by
  unfold PairEvent radius at hω hη
  constructor <;> apply Fin.ext <;> omega

/-- Counting independence by injection: overwrite the two fixed coordinates with
arbitrary fresh radii. Distinctness of the coordinates makes this injective. -/
theorem two_coordinate_count {R : ℕ} (S : Finset (I → Fin R)) (i j : I)
    (hij : i ≠ j)
    (hfixed : ∀ ω ∈ S, ∀ η ∈ S, ω i = η i ∧ ω j = η j) :
    S.card * R ^ 2 ≤ Fintype.card (I → Fin R) := by
  classical
  let f : (↥S × (Fin R × Fin R)) → (I → Fin R) := fun x =>
    Function.update (Function.update x.1.val i x.2.1) j x.2.2
  have hinj : Function.Injective f := by
    rintro ⟨ω, a, b⟩ ⟨η, c, e⟩ h
    have ha : a = c := by
      have := congrFun h i
      simpa [f, Function.update_of_ne hij] using this
    have hb : b = e := by
      have := congrFun h j
      simpa [f] using this
    have hcoords := hfixed ω.val ω.property η.val η.property
    have hωη : ω = η := by
      apply Subtype.ext
      funext k
      by_cases hki : k = i
      · subst k; exact hcoords.1
      by_cases hkj : k = j
      · subst k; exact hcoords.2
      have := congrFun h k
      simpa [f, Function.update_of_ne hki, Function.update_of_ne hkj] using this
    subst η; subst c; subst e; rfl
  simpa [Fintype.card_prod, sq] using Fintype.card_le_of_injective f hinj

omit [Fintype V] in
/-- The exact finite `R⁻²` upper bound for an ordered-pair/shift event. -/
theorem pairEvent_count (d : I → V → ℕ) (R : ℕ) (v : V) (i j : I)
    (δ : ℤ) (hij : i ≠ j) :
    (univ.filter (PairEvent d v i j δ : (I → Fin R) → Prop)).card * R ^ 2 ≤
      Fintype.card (I → Fin R) := by
  classical
  apply two_coordinate_count _ i j hij
  intro ω hω η hη
  exact pairEvent_coordinates (mem_filter.mp hω).2 (mem_filter.mp hη).2

omit [Fintype V] in
/-- Both centers of every shell event are relevant. -/
theorem pairEvent_relevant {d : I → V → ℕ} {R : ℕ} {v : V} {i j : I}
    {δ : ℤ} {ω : I → Fin R} (hδ : δ ∈ shifts) (h : PairEvent d v i j δ ω) :
    i ∈ relevant d R v ∧ j ∈ relevant d R v := by
  classical
  have hi := (ω i).isLt
  have hj := (ω j).isLt
  have hd : δ = -1 ∨ δ = 0 ∨ δ = 1 := by simpa [shifts] using hδ
  simp only [relevant, mem_filter, mem_univ, true_and]
  unfold PairEvent radius at h
  rcases hd with hd | hd | hd <;> subst δ <;> constructor <;> omega

/-- Relevant ordered distinct pairs, together with exactly three shifts. -/
noncomputable def witnesses (d : I → V → ℕ) (R : ℕ) (v : V) :
    Finset ((I × I) × ℤ) := (relevant d R v).offDiag ×ˢ shifts

omit [Fintype V] in
/-- The truncated subtraction handles zero and one relevant center exactly. -/
theorem witnesses_card_le (d : I → V → ℕ) (R M : ℕ) (v : V)
    (hoverlap : (relevant d R v).card ≤ M) :
    (witnesses d R v).card ≤ 3 * M * (M - 1) := by
  classical
  have hc : shifts.card = 3 := by norm_num [shifts]
  have hp : (relevant d R v).offDiag.card =
      (relevant d R v).card * ((relevant d R v).card - 1) := by
    rw [offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  calc
    (witnesses d R v).card =
        ((relevant d R v).card * ((relevant d R v).card - 1)) * 3 := by
      simp only [witnesses, card_product, hp, hc]
    _ ≤ (M * (M - 1)) * 3 := Nat.mul_le_mul_right 3
      (Nat.mul_le_mul hoverlap (Nat.sub_le_sub_right hoverlap 1))
    _ = 3 * M * (M - 1) := by ring

/-- Per-vertex union bound, proved by counting actual assignments. -/
theorem vertex_count (d : I → V → ℕ) (R M : ℕ) (v : V)
    (hoverlap : (relevant d R v).card ≤ M) :
    (univ.filter (fun ω : I → Fin R => v ∈ junction d ω)).card * R ^ 2 ≤
      3 * M * (M - 1) * Fintype.card (I → Fin R) := by
  classical
  let E : ((I × I) × ℤ) → Finset (I → Fin R) := fun w =>
    univ.filter (PairEvent d v w.1.1 w.1.2 w.2)
  have hsub : (univ.filter (fun ω : I → Fin R => v ∈ junction d ω)) ⊆
      (witnesses d R v).biUnion E := by
    intro ω hω
    rcases (mem_filter.mp ((mem_filter.mp hω).2)).2 with ⟨i, j, hij, δ, hδ, he⟩
    have hrel := pairEvent_relevant hδ he
    apply mem_biUnion.mpr
    refine ⟨((i, j), δ), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_offDiag.mpr ⟨hrel.1, hrel.2, hij⟩, hδ⟩
    · exact mem_filter.mpr ⟨mem_univ _, he⟩
  calc
    _ ≤ ((witnesses d R v).biUnion E).card * R ^ 2 :=
      Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ w ∈ witnesses d R v, (E w).card) * R ^ 2 :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ w ∈ witnesses d R v, (E w).card * R ^ 2 := by rw [sum_mul]
    _ ≤ ∑ _w ∈ witnesses d R v, Fintype.card (I → Fin R) := by
      apply sum_le_sum
      intro w hw
      have hij := (mem_offDiag.mp (mem_product.mp hw).1).2.2
      exact pairEvent_count d R v w.1.1 w.1.2 w.2 hij
    _ = (witnesses d R v).card * Fintype.card (I → Fin R) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (witnesses_card_le d R M v hoverlap)

/-- Double counting assignments and vertices, with no probability assumptions. -/
theorem double_count (d : I → V → ℕ) (R : ℕ) :
    (∑ ω : I → Fin R, (junction d ω).card) =
      ∑ v : V, (univ.filter (fun ω : I → Fin R => v ∈ junction d ω)).card := by
  classical
  simp only [junction, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro ω _
  simp

/-- Exact cross-multiplied double average over all independent assignments. -/
theorem double_average_nat (d : I → V → ℕ) (R M : ℕ)
    (hoverlap : ∀ v, (relevant d R v).card ≤ M) :
    (∑ ω : I → Fin R, (junction d ω).card) * R ^ 2 ≤
      (3 * M * (M - 1) * Fintype.card V) * Fintype.card (I → Fin R) := by
  classical
  rw [double_count, sum_mul]
  calc
    _ ≤ ∑ _v : V, 3 * M * (M - 1) * Fintype.card (I → Fin R) := by
      exact sum_le_sum fun v _ => vertex_count d R M v (hoverlap v)
    _ = _ := by simp; ring

/-- Some actual independent assignment attains the stated junction bound. -/
theorem exists_junction_bound_nat (d : I → V → ℕ) (R M : ℕ) (hR : 1 ≤ R)
    (hoverlap : ∀ v, (relevant d R v).card ≤ M) :
    ∃ ω : I → Fin R,
      (junction d ω).card * R ^ 2 ≤ 3 * M * (M - 1) * Fintype.card V := by
  classical
  letI : NeZero R := ⟨by omega⟩
  have hs : (univ : Finset (I → Fin R)).Nonempty := univ_nonempty
  have hsum := double_average_nat d R M hoverlap
  have h : (∑ ω : I → Fin R, (junction d ω).card * R ^ 2) ≤
      ∑ _ω : I → Fin R, 3 * M * (M - 1) * Fintype.card V := by
    calc
      _ = (∑ ω : I → Fin R, (junction d ω).card) * R ^ 2 := (sum_mul _ _ _).symm
      _ ≤ _ := hsum
      _ = _ := by simp only [sum_const, card_univ, smul_eq_mul]; ring
  obtain ⟨ω, _, hω⟩ := exists_le_of_sum_le hs h
  exact ⟨ω, hω⟩

/-- Real-valued form of the manuscript bound. The coefficient uses real
subtraction; zero and one overlap are treated before casting Nat subtraction. -/
theorem exists_junction_bound (d : I → V → ℕ) (R M : ℕ) (hR : 1 ≤ R)
    (hoverlap : ∀ v, (relevant d R v).card ≤ M) :
    ∃ ω : I → Fin R,
      ((junction d ω).card : ℝ) ≤
        3 * (M : ℝ) * ((M : ℝ) - 1) * Fintype.card V / (R : ℝ) ^ 2 := by
  obtain ⟨ω, hω⟩ := exists_junction_bound_nat d R M hR hoverlap
  refine ⟨ω, ?_⟩
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  apply (le_div_iff₀ (sq_pos_of_pos hRp)).mpr
  by_cases hM : M = 0
  · subst M
    have hz : (junction d ω).card = 0 := by
      have hpos : 0 < R ^ 2 := pow_pos (by omega) _
      simp only [Nat.mul_zero, Nat.zero_mul] at hω
      nlinarith
    simp [hz]
  · have hm : 1 ≤ M := by omega
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; norm_num
    have hh : ((junction d ω).card : ℝ) * (R : ℝ) ^ 2 ≤
        3 * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Fintype.card V := by exact_mod_cast hω
    rwa [hcast] at hh

/-- The finite uniform expectation, displayed with the exact real coefficient. -/
theorem double_average (d : I → V → ℕ) (R M : ℕ) (hR : 1 ≤ R)
    (hoverlap : ∀ v, (relevant d R v).card ≤ M) :
    (∑ ω : I → Fin R, ((junction d ω).card : ℝ)) /
        (Fintype.card (I → Fin R) : ℝ) ≤
      3 * (M : ℝ) * ((M : ℝ) - 1) * Fintype.card V / (R : ℝ) ^ 2 := by
  classical
  letI : NeZero R := ⟨by omega⟩
  have hN : (0 : ℝ) < Fintype.card (I → Fin R) := by
    exact_mod_cast Fintype.card_pos (α := I → Fin R)
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hc : ((3 * M * (M - 1) : ℕ) : ℝ) =
      3 * (M : ℝ) * ((M : ℝ) - 1) := by
    cases M with
    | zero => norm_num
    | succ m => simp only [Nat.succ_sub_one, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]; ring
  have hh : (∑ ω : I → Fin R, ((junction d ω).card : ℝ)) * (R : ℝ) ^ 2 ≤
      ((3 * M * (M - 1) : ℕ) : ℝ) * (Fintype.card V : ℝ) *
        (Fintype.card (I → Fin R) : ℝ) := by
    exact_mod_cast double_average_nat d R M hoverlap
  rw [hc] at hh
  exact (div_le_div_iff₀ hN (sq_pos_of_pos hRp)).mpr hh

end FractionalDimension.JunctionAverage
