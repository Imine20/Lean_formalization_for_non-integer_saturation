import FractionalDimension.KPHighRankIndependentFailure

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Transposition exchanges the two genuine sum-code factors. -/
theorem transpose_sum_iff (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (M : I → J → F2) :
    Matrix.transpose M ∈ colSpace CB ⊔ rowSpace CA ↔ M ∈ colSpace CA ⊔ rowSpace CB := by
  constructor
  · intro h
    change (fun j i => M i j) ∈ colSpace CB ⊔ rowSpace CA at h
    obtain ⟨c, hc, r, hr, he⟩ := Submodule.mem_sup.mp h
    apply Submodule.mem_sup.mpr
    refine ⟨(fun i j => r j i), hr, (fun i j => c j i), hc, ?_⟩
    funext i j
    change r j i + c j i = M i j
    have hh := congrFun (congrFun he j) i
    change c j i + r j i = M i j at hh
    exact (add_comm _ _).trans hh
  · intro h
    obtain ⟨c, hc, r, hr, he⟩ := Submodule.mem_sup.mp h
    change (fun j i => M i j) ∈ colSpace CB ⊔ rowSpace CA
    apply Submodule.mem_sup.mpr
    refine ⟨(fun j i => r i j), hr, (fun j i => c i j), hc, ?_⟩
    funext j i
    change r i j + c i j = M i j
    have hh := congrFun (congrFun he i) j
    change c i j + r i j = M i j at hh
    exact (add_comm _ _).trans hh

theorem transpose_gridWeight (M : I → J → F2) : gridWeight (Matrix.transpose M) = gridWeight M := by
  classical
  unfold gridWeight weight
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Complement-and-swap preserves the quarter/three-quarter product ensemble. -/
noncomputable def dualSwap (p : Submodule F2 (I → F2) × Submodule F2 (J → F2)) :=
  (binaryDual p.2, binaryDual p.1)

theorem dualSwap_involutive : Function.Involutive (@dualSwap I I _ _) := by
  intro p
  simp [dualSwap, binaryDual_involutive]

noncomputable def dualHighRankBad (n u v R t : ℕ) := by
  classical
  exact (pairEnsemble (I := Fin n) (J := Fin n) u v).filter
    (fun p => ∃ M : Fin n → Fin n → F2,
      R < Matrix.rank M ∧ gridWeight M ≤ t ∧
        M ∈ colSpace (binaryDual p.1) ⊔ rowSpace (binaryDual p.2))

/-- Dual failure is counted by the primal event after transpose and order swap. -/
theorem dual_failure_card_le (d : ℕ) :
    (dualHighRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card ≤
      (highRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card := by
  classical
  apply Finset.card_le_card_of_injOn dualSwap
  · intro p hp
    obtain ⟨hp, M, hr, hw, hm⟩ := Finset.mem_filter.mp hp
    have hh : Module.finrank F2 p.1 = 256*d ∧ Module.finrank F2 p.2 = 768*d := by
      simpa [pairEnsemble, subspacesWithin] using hp
    apply Finset.mem_filter.mpr
    refine ⟨?_, Matrix.transpose M, ?_, ?_, ?_⟩
    · simp [pairEnsemble, subspacesWithin, dualSwap, binaryDual_finrank, hh.1, hh.2]
      <;> omega
    · have hrank := Matrix.rank_transpose (Matrix.of M)
      exact hr.trans_eq hrank.symm
    · rwa [transpose_gridWeight]
    · exact (transpose_sum_iff _ _ M).mpr hm
  · intro p _ q _ he
    exact dualSwap_involutive.injective he

theorem dual_failure_scaled (d : ℕ) (hd : 1 ≤ d) :
    8 * (dualHighRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card ≤
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card :=
  (Nat.mul_le_mul_left 8 (dual_failure_card_le d)).trans (primal_failure_scaled d hd)

theorem dual_failure_fraction (d : ℕ) (hd : 1 ≤ d) :
    ((dualHighRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)).card : ℚ) /
      (pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)).card ≤ 1/8 := by
  apply le_trans _ (primal_failure_fraction d hd)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast dual_failure_card_le d

end FractionalDimension.KPHighRankIndependent
