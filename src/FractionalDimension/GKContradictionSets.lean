import FractionalDimension.GKContradictionScalar
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed

theorem contradiction_small_sets (A N rho Delta alpha g : ℝ)
    (hg : 0 < g) (hr : 0 < rho) (hd : 0 < Delta) (hα : alpha ≤ 1/2)
    (hA : A ≤ N) (hN : N ≤ alpha*rho/2*g) :
    Delta*Delta*A/g ≤ alpha*rho*Delta^2/2 ∧ Delta*A/g ≤ rho*Delta/4 := by
  have hfirst := mul_le_mul_of_nonneg_left (hA.trans hN) (sq_nonneg Delta)
  have hh : alpha*rho/2*g ≤ rho/4*g := by nlinarith [mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ rho*g)]
  have hsecond := mul_le_mul_of_nonneg_left (hA.trans (hN.trans hh)) hd.le
  constructor <;> apply (div_le_iff₀ hg).mpr <;> nlinarith

section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- All four active-set bounds count genuine occurrences in the selected arrays. -/
theorem contradiction_all_active_le_norm
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (d : GlobalData G I J) (hd : d.Compatible a b p q CA CB) :
    (Finset.univ.filter (fun h => view00 d.cross h ≠ 0)).card ≤ d.norm ∧
    (Finset.univ.filter (fun h => view10 a p (d.word a b p q) h ≠ 0)).card ≤ d.norm ∧
    (Finset.univ.filter (fun h => view01 b q (d.word a b p q) h ≠ 0)).card ≤ d.norm ∧
    (Finset.univ.filter (fun h => view11 a b p q d.cross h ≠ 0)).card ≤ d.norm := by
  exact ⟨directions_cross_active00_le_norm d,
    (directions_original_active_le_norm a b p q CA CB d hd).1,
    (directions_original_active_le_norm a b p q CA CB d hd).2,
    global_cross_active11_le_norm a b p q CA CB d hd⟩
end
end FractionalDimension.GKDistance
