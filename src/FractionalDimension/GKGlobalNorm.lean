import FractionalDimension.GKGlobalMinimal
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G K V : Type*} [Fintype G] [Fintype K] [Zero V]

/-- Occurrence-wise endpoint reindexing preserves the total number of active
lines, even when distinct labels give identical group values. -/
theorem global_sum_weight_reindex (c : G → K → V) (e : K ≃ K) (t : K → G ≃ G) :
    (∑ g, weight (fun k => c (t k g) (e k))) = ∑ g, weight (c g) := by
  classical
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have he (k : K) : (∑ g, if c (t k g) (e k) ≠ 0 then (1 : ℕ) else 0) =
      ∑ g, if c g (e k) ≠ 0 then (1 : ℕ) else 0 :=
    Equiv.sum_comp (t k) (fun g => if c g (e k) ≠ 0 then (1 : ℕ) else 0)
  simp_rw [he]
  calc
    _ = ∑ k, ∑ g, if c g k ≠ 0 then (1 : ℕ) else 0 :=
      Equiv.sum_comp e (fun k => ∑ g, if c g k ≠ 0 then (1 : ℕ) else 0)
    _ = _ := Finset.sum_comm
end
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

theorem global_assemble_norm (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (c10 r10 c01 r01 : G → I → J → F2) :
    (assembleGlobal a b invI invJ c10 r10 c01 r01).norm =
      (∑ h, (nonzeroCols (c10 h) + nonzeroRows (r10 h))) +
      (∑ h, (nonzeroCols (c01 h) + nonzeroRows (r01 h))) := by
  have hc00 : (∑ h, nonzeroCols (view00 (global01 b invJ c01) h)) = ∑ h, nonzeroCols (c01 h) := by
    exact global_sum_weight_reindex (fun g j i => c01 g i j) invJ (fun j => Equiv.mulRight (b j))
  have hr00 : (∑ h, nonzeroRows (view00 (global10 a invI r10) h)) = ∑ h, nonzeroRows (r10 h) := by
    exact global_sum_weight_reindex r10 invI (fun i => Equiv.mulLeft (a i))
  have hc11 : (∑ h, nonzeroCols (view11 a b invI invJ (global10 a invI c10) h)) =
      ∑ h, nonzeroCols (c10 h) := by
    have he : view11 a b invI invJ (global10 a invI c10) =
        fun h i j => c10 (h * (b (invJ.symm j))⁻¹) i (invJ.symm j) := by
      funext h i j; simp [view11, global10, mul_assoc]
    rw [he]
    exact global_sum_weight_reindex (fun g j i => c10 g i j) invJ.symm
      (fun j => Equiv.mulRight (b (invJ.symm j))⁻¹)
  have hr11 : (∑ h, nonzeroRows (view11 a b invI invJ (global01 b invJ r01) h)) =
      ∑ h, nonzeroRows (r01 h) := by
    have he : view11 a b invI invJ (global01 b invJ r01) =
        fun h i j => r01 ((a (invI.symm i))⁻¹ * h) (invI.symm i) j := by
      funext h i j; simp [view11, global01, mul_assoc]
    rw [he]
    exact global_sum_weight_reindex r01 invI.symm (fun i => Equiv.mulLeft (a (invI.symm i))⁻¹)
  simp only [GlobalData.norm, assembleGlobal, Finset.sum_add_distrib]
  omega
end
end FractionalDimension.GKDistance
