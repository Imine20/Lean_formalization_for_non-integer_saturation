import FractionalDimension.GKTensor
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Finset.Powerset

/-! Necessary finite counting and parameter lemmas for local-code existence.
This module does not assert the random-code expansion theorem. -/
namespace FractionalDimension.GKLocalExistence
open scoped BigOperators
open GKDistance

section Parameters
variable {I J : Type*} [Fintype I] [Fintype J]

theorem productExpansion_mono {CA : Submodule F2 (I → F2)}
    {CB : Submodule F2 (J → F2)} {r s d : ℝ}
    (h : ProductExpansion CA CB r d) (hs : s ≤ r) (hd : 0 ≤ d) :
    ProductExpansion CA CB s d := by
  intro z hz
  obtain ⟨c, hc, a, ha, he, hb⟩ := h z hz
  refine ⟨c, hc, a, ha, he, le_trans ?_ hb⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hd) (by positivity)

theorem positive_rational_below {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < r := by
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  exact ⟨q, by exact_mod_cast hq, hqr⟩

theorem rational_degree_threshold (q : ℚ) (hq : 0 < q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (2 : ℝ) < (q : ℝ) * n := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) / q)
  refine ⟨N, fun n hn => ?_⟩
  have h : (2 : ℝ) / q < n := hN.trans_le (by exact_mod_cast hn)
  have := (div_lt_iff₀ hp).mp h
  nlinarith
/-- Counting active coordinates is bounded by the ambient length. -/
theorem weight_le_card {T V : Type*} [Fintype T] [Zero V] (x : T → V) :
    weight x ≤ Fintype.card T := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)

/-- The large-weight case of the expansion proof needs no random-code input. -/
theorem largeWord_decomposition (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (rho d : ℝ) (hp : 0 ≤ rho * d)
    (z : I → J → F2) (hz : z ∈ colSpace CA ⊔ rowSpace CB)
    (hw : rho * d * (Fintype.card I + Fintype.card J : ℕ) ≤ gridWeight z) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, z = c + r ∧
      rho * d * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight z := by
  obtain ⟨c, hc, r, hr, he⟩ := Submodule.mem_sup.mp hz
  refine ⟨c, hc, r, hr, he.symm, le_trans ?_ hw⟩
  apply mul_le_mul_of_nonneg_left _ hp
  have h : nonzeroCols c + nonzeroRows r ≤ Fintype.card I + Fintype.card J := by
    have h1 : nonzeroCols c ≤ Fintype.card J := weight_le_card _
    have h2 : nonzeroRows r ≤ Fintype.card I := weight_le_card _
    omega
  exact_mod_cast h

end Parameters

section Counting
variable {K : Type*} [Fintype K]
noncomputable local instance : DecidableEq K := Classical.decEq K

/-- The binary field has no nonzero value other than one. -/
theorem binary_eq_one {a : F2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

/-- Binary vectors correspond exactly to their supports. -/
noncomputable def supportEquiv : (K → F2) ≃ Finset K := by
  classical
  exact
    { toFun := fun x => Finset.univ.filter (fun k => x k ≠ 0)
      invFun := fun s k => if k ∈ s then 1 else 0
      left_inv := by
        intro x
        funext k
        by_cases hk : x k = 0
        · simp [hk]
        · simp [binary_eq_one hk]
      right_inv := by
        intro s
        ext k
        simp }

theorem weight_support (x : K → F2) :
    weight x = (supportEquiv x).card := by
  classical
  unfold weight
  apply congrArg Finset.card
  ext k
  simp [supportEquiv]

/-- Exact finite Hamming ball, without an entropy estimate. -/
noncomputable def hammingBall (t : ℕ) : Finset (K → F2) := by
  classical
  exact Finset.univ.filter (fun x => weight x ≤ t)

/-- Exact binary weight distribution. -/
theorem weight_shell_card (t : ℕ) :
    (Finset.univ.filter (fun x : K → F2 => weight x = t)).card =
      (Fintype.card K).choose t := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun x _ => supportEquiv x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (weight_support x).symm.trans hx⟩
  · intro x hx y hy he
    exact supportEquiv.injective he
  · intro s hs
    refine ⟨supportEquiv.symm s, ?_, supportEquiv.apply_symm_apply s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [weight_support, supportEquiv.apply_symm_apply]
    exact (Finset.mem_powersetCard.mp hs).2

/-- Exact Hamming-ball count, also valid when the radius exceeds the length. -/
theorem hammingBall_card (t : ℕ) :
    (hammingBall (K := K) t).card =
      ∑ k ∈ Finset.range (t + 1), (Fintype.card K).choose k := by
  classical
  have hm : Set.MapsTo (fun x : K → F2 => weight x)
      (hammingBall (K := K) t) (Finset.range (t + 1)) := by
    intro x hx
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_coe] at hx ⊢
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← weight_shell_card (K := K) k]
  apply congrArg Finset.card
  ext x
  have hk' := Finset.mem_range.mp hk
  simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The span image used to count sparse subspaces by sparse generating tuples. -/
noncomputable def sparseSpans (m t : ℕ) : Finset (Submodule F2 (K → F2)) := by
  classical
  exact (Finset.univ.filter (fun v : Fin m → (K → F2) => ∀ i, weight (v i) ≤ t)).image
    (fun v => Submodule.span F2 (Set.range v))

theorem mem_sparseSpans (m t : ℕ) (U : Submodule F2 (K → F2)) :
    U ∈ sparseSpans m t ↔ ∃ v : Fin m → (K → F2),
      (∀ i, weight (v i) ≤ t) ∧ Submodule.span F2 (Set.range v) = U := by
  classical
  simp [sparseSpans]

theorem sparseSpans_card_le (m t : ℕ) :
    (sparseSpans (K := K) m t).card ≤ (hammingBall (K := K) t).card ^ m := by
  classical
  let T := Finset.univ.filter (fun v : Fin m → (K → F2) => ∀ i, weight (v i) ≤ t)
  have hi : Function.Injective (fun v : ↥T =>
      (fun i : Fin m => (⟨v.val i, by simpa [hammingBall] using
        (Finset.mem_filter.mp v.property).2 i⟩ : ↥(hammingBall (K := K) t)))) := by
    intro v w h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hc := Fintype.card_le_of_injective _ hi
  have hT : T.card ≤ (hammingBall (K := K) t).card ^ m := by
    simpa using hc
  exact (Finset.card_image_le).trans hT

/-- A union bound in the exact finite space of code choices. -/
theorem exists_outside_two {X : Type*} [DecidableEq X]
    (S A B : Finset X) (h : A.card + B.card < S.card) :
    ∃ x ∈ S, x ∉ A ∧ x ∉ B := by
  classical
  have hn : ¬ S ⊆ A ∪ B := by
    intro hs
    have := (Finset.card_le_card hs).trans (Finset.card_union_le A B)
    omega
  obtain ⟨x, hx, hnot⟩ := Finset.not_subset.mp hn
  exact ⟨x, hx, by simpa only [Finset.mem_union, not_or] using hnot⟩

end Counting

section Dual
variable {K : Type*} [Fintype K]

theorem binaryDual_finrank (C : Submodule F2 (K → F2)) :
    Module.finrank F2 (binaryDual C) = Fintype.card K - Module.finrank F2 C := by
  change Module.finrank F2 ((dotBilin (K := K)).orthogonal C) = _
  rw [LinearMap.BilinForm.finrank_orthogonal dotBilin_nondegenerate]
  simp

/-- Duality preserves exact uniform counting, with no independence assertion. -/
noncomputable def binaryDualEquiv : Submodule F2 (K → F2) ≃ Submodule F2 (K → F2) where
  toFun := binaryDual
  invFun := binaryDual
  left_inv := binaryDual_involutive
  right_inv := binaryDual_involutive

end Dual
/-- The requested statement, recorded as a proposition, not asserted as a theorem. -/
def SimultaneousLocalCodeExistence : Prop :=
  ∃ q : ℚ, 0 < q ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ CA CB : Submodule F2 (Fin n → F2),
      Module.finrank F2 CA = n / 4 ∧
      Module.finrank F2 CB = n - n / 4 ∧
      ProductExpansion CA CB (q : ℝ) n ∧
      ProductExpansion (binaryDual CA) (binaryDual CB) (q : ℝ) n ∧
      (2 : ℝ) < (q : ℝ) * n

/-- The prescribed integer dimensions stay uniformly away from both endpoints. -/
theorem quarter_dimensions_interior (n : ℕ) (hn : 16 ≤ n) :
    n < 8 * (n / 4) ∧ 8 * (n / 4) < 7 * n ∧
    n < 8 * (n - n / 4) ∧ 8 * (n - n / 4) < 7 * n := by
  omega

end FractionalDimension.GKLocalExistence
