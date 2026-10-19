import FractionalDimension.GKPartition
import FractionalDimension.GKAdjoint
import FractionalDimension.GKPatch
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

theorem weight_controls_dual_two_norms (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta : ℝ) (H : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (w : Face G I J → F2) (c00 r00 c11 r11 : G → I → J → F2)
    (h00 : ∀ h, MinimalDecomposition CA CB (view00 w h) (c00 h) (r00 h))
    (h11 : ∀ h, MinimalDecomposition CA CB (view11 a b invI invJ w h) (c11 h) (r11 h)) :
    rho * Delta / 2 *
      ((∑ h, (nonzeroCols (c00 h) + nonzeroRows (r00 h) : ℕ)) +
       (∑ h, (nonzeroCols (c11 h) + nonzeroRows (r11 h) : ℕ)) : ℕ) ≤ (weight w : ℝ) := by
  have hA := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => minimal_decomposition_robust H hpos _ _ _ (h00 h))
  have hB := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => minimal_decomposition_robust H hpos _ _ _ (h11 h))
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← weight_eq_sum_view00 w] at hA
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← weight_eq_sum_view11 a b invI invJ w] at hB
  push_cast at hA hB ⊢
  linarith

/-- Actual uploaded-code pure-X logicals have minimum-line local representations
with the LZ weight/norm inequality, proved from spanning and product expansion.
No global lower bound on the norm is included in the hypotheses or conclusion. -/
theorem pureX_logical_representation
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (w : Face G I J → F2)
    (hw : (code a b invI invJ u v r z hA hB).Logical (faceVector w,0)) :
    ∃ c10 r10 c01 r01 : G → I → J → F2,
      (∀ h, MinimalDecomposition CA CB (view10 a invI w h) (c10 h) (r10 h)) ∧
      (∀ h, MinimalDecomposition CA CB (view01 b invJ w h) (c01 h) (r01 h)) ∧
      rho * Delta / 2 *
        ((∑ h, (nonzeroCols (c10 h) + nonzeroRows (r10 h) : ℕ)) +
         (∑ h, (nonzeroCols (c01 h) + nonzeroRows (r01 h) : ℕ)) : ℕ) ≤
          (pauliWeight (faceVector w,0) : ℝ) := by
  classical
  obtain ⟨h10,h01⟩ := seed_pureX_local_sum_of_spanning a b invI invJ u v r z hA hB CA CB hr hz w hw.1
  choose c10 r10 hm10 using fun h => exists_minimal_decomposition CA CB _ (h10 h)
  choose c01 r01 hm01 using fun h => exists_minimal_decomposition CA CB _ (h01 h)
  refine ⟨c10,r10,c01,r01,hm10,hm01,?_⟩
  rw [pureX_face_weight]
  exact weight_controls_two_norms a b invI invJ CA CB rho Delta H.primal
    (mul_nonneg H.rho_pos.le (Nat.cast_nonneg _)) w c10 r10 c01 r01 hm10 hm01

/-- The corresponding actual uploaded-code pure-Z representation, using the
genuine dual pair product expansion. -/
theorem pureZ_logical_representation
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (w : Face G I J → F2)
    (hw : (code a b invI invJ u v r z hA hB).Logical (0,faceVector w)) :
    ∃ c00 r00 c11 r11 : G → I → J → F2,
      (∀ h, MinimalDecomposition (binaryDual CA) (binaryDual CB) (view00 w h) (c00 h) (r00 h)) ∧
      (∀ h, MinimalDecomposition (binaryDual CA) (binaryDual CB) (view11 a b invI invJ w h) (c11 h) (r11 h)) ∧
      rho * Delta / 2 *
        ((∑ h, (nonzeroCols (c00 h) + nonzeroRows (r00 h) : ℕ)) +
         (∑ h, (nonzeroCols (c11 h) + nonzeroRows (r11 h) : ℕ)) : ℕ) ≤
          (pauliWeight (0,faceVector w) : ℝ) := by
  classical
  obtain ⟨h00,h11⟩ := seed_pureZ_local_sum_of_spanning a b invI invJ u v r z hA hB CA CB hu hv w hw.1
  choose c00 r00 hm00 using fun h => exists_minimal_decomposition _ _ _ (h00 h)
  choose c11 r11 hm11 using fun h => exists_minimal_decomposition _ _ _ (h11 h)
  refine ⟨c00,r00,c11,r11,hm00,hm11,?_⟩
  rw [pureZ_face_weight]
  exact weight_controls_dual_two_norms a b invI invJ _ _ rho Delta H.dual
    (mul_nonneg H.rho_pos.le (Nat.cast_nonneg _)) w c00 r00 c11 r11 hm00 hm11
end
end FractionalDimension.GKDistance
