import FractionalDimension.KPHighRankIndependentRates
import FractionalDimension.KPHamming
import Mathlib.Logic.Equiv.Fin.Basic

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPHamming
open scoped BigOperators

/-- Entrywise flattening is a bijection, so matrices are counted without encodings
or multiplicities. -/
def flatten {n : ℕ} (M : Fin n → Fin n → F2) : Fin (n*n) → F2 :=
  fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

theorem flatten_injective (n : ℕ) : Function.Injective (@flatten n) := by
  intro M N h
  funext i j
  have hh := congrFun h (finProdFinEquiv (i,j))
  simpa [flatten] using hh

/-- The frozen matrix Hamming weight is exactly the weight of the flattened word. -/
theorem flatten_weight {n : ℕ} (M : Fin n → Fin n → F2) :
    weight (flatten M) = gridWeight M := by
  classical
  have hw {T : Type} [Fintype T] (x : T → F2) :
      weight x = ∑ i, if x i = 0 then 0 else 1 := by
    unfold weight
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp_all
  rw [hw]
  unfold gridWeight
  simp_rw [hw]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [flatten, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

noncomputable def lowMatrices (n t : ℕ) : Finset (Fin n → Fin n → F2) := by
  classical
  exact Finset.univ.filter (fun M => gridWeight M ≤ t)

/-- Actual low-weight matrices inject into the exact frozen Hamming ball. -/
theorem lowMatrices_card_le (n t : ℕ) :
    (lowMatrices n t).card ≤ (hammingBall (K := Fin (n*n)) t).card := by
  classical
  apply Finset.card_le_card_of_injOn flatten
  · intro M hM
    simp only [Finset.mem_coe, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [flatten_weight]
    exact (Finset.mem_filter.mp hM).2
  · intro M _ N _ h
    exact flatten_injective n h

/-- Elementary matrix-ball bound at the deliberately coarse frozen radius. -/
theorem lowMatrices_length_1024 (d : ℕ) :
    (lowMatrices (1024*d) (d^2/4)).card ≤ 2^(14336*d^2) := by
  have he : (1024*d)*(1024*d) = 1024*(1024*d^2) := by ring
  have hmono : (hammingBall (K := Fin ((1024*d)*(1024*d))) (d^2/4)).card ≤
      (hammingBall (K := Fin ((1024*d)*(1024*d))) (1024*d^2)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  apply (lowMatrices_card_le _ _).trans (hmono.trans ?_)
  rw [he]
  convert hammingBall_length_1024 (1024*d^2) using 1 <;> congr 1 <;> ring

/-- This is the actual event whose probability is required: there exists a
high-rank small-weight matrix in the sum code. -/
noncomputable def highRankBad (n u v R t : ℕ) := by
  classical
  exact (pairEnsemble (I := Fin n) (J := Fin n) u v).filter
    (fun p => ∃ M : Fin n → Fin n → F2,
      R < Matrix.rank M ∧ gridWeight M ≤ t ∧ M ∈ colSpace p.1 ⊔ rowSpace p.2)

/-- Union bound over actual matrices, with no independence assumption on the
matrix events. Independence applies only to sampling the two code coordinates. -/
theorem highRankBad_scaled_le (n u v R t E C : ℕ)
    (hfixed : ∀ M : Fin n → Fin n → F2, R < Matrix.rank M →
      (matrixPairs u v M).card * 2^E ≤ C * (pairEnsemble (I := Fin n) (J := Fin n) u v).card) :
    (highRankBad n u v R t).card * 2^E ≤
      (lowMatrices n t).card * C * (pairEnsemble (I := Fin n) (J := Fin n) u v).card := by
  classical
  let T := (lowMatrices n t).filter (fun M => R < Matrix.rank M)
  have hcover : highRankBad n u v R t ⊆ T.biUnion (fun M => matrixPairs u v M) := by
    intro p hp
    obtain ⟨hp, M, hr, hw, hm⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_biUnion.mpr
    have hM : M ∈ lowMatrices n t := by
      simpa only [lowMatrices, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    exact ⟨M, Finset.mem_filter.mpr ⟨hM, hr⟩,
      Finset.mem_filter.mpr ⟨hp, hm⟩⟩
  calc
    _ ≤ (T.biUnion (fun M => matrixPairs u v M)).card * 2^E :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
    _ ≤ (∑ M ∈ T, (matrixPairs u v M).card) * 2^E :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ M ∈ T, (matrixPairs u v M).card * 2^E := Finset.sum_mul _ _ _
    _ ≤ ∑ _M ∈ T, C * (pairEnsemble (I := Fin n) (J := Fin n) u v).card := by
      apply Finset.sum_le_sum
      intro M hM
      exact hfixed M (Finset.mem_filter.mp hM).2
    _ = T.card * C * (pairEnsemble (I := Fin n) (J := Fin n) u v).card := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _)))

end FractionalDimension.KPHighRankIndependent
