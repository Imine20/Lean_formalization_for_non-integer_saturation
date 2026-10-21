import InitialGap.PrincipalComplexAtlas
import InitialGap.PrincipalChartTransitions
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Smooth compatibility of the actual principal quotient atlas.
No supplied smooth atlas, transition function, or manifold certificate is used. -/
open UpperHalfPlane Topology Filter
open scoped Manifold ContDiff
namespace InitialGap.PrincipalSmoothAtlas20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalComplexAtlas20261016 PrincipalChartTransitions20261016
noncomputable section

/-- Actual determinant-one integral matrices have no complex denominator zero
on the upper half-plane. -/
lemma complexMobius_denominator_ne_zero
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) :
    (g 1 0 : ℂ)*z+(g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp at hi hr
  have hc : (g 1 0 : ℝ) = 0 := by exact_mod_cast hi.resolve_right hz.ne'
  have hd : (g 1 1 : ℝ) = 0 := by simpa [hc] using hr
  have hdet := InitialGap.integral_det g
  rw [hc,hd] at hdet
  norm_num at hdet

/-- Actual rational Mobius maps are complex C-infinity on their genuine domain. -/
theorem complexMobius_contDiffAt
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) :
    ContDiffAt ℂ ∞ (complexMobius g) z := by
  exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
    (complexMobius_denominator_ne_zero g z hz)

/-- At every actual complex chart overlap, the transition agrees on an open
complex neighborhood with ONE derived genuine Gamma(N) Mobius map. -/
theorem complexChart_transition_locally_mobius (N : ℕ) (hN : 3 ≤ N)
    (q r : PrincipalSurface N) (z : ℂ)
    (hz : z ∈ ((complexChart N hN q).symm.trans (complexChart N hN r)).source) :
    ∃ g : CongruenceSubgroup.Gamma N, ∃ V : Set ℂ,
      IsOpen V ∧ z ∈ V ∧
      Set.EqOn (((complexChart N hN q).symm.trans (complexChart N hN r)) : ℂ → ℂ)
        (complexMobius g.val) V := by
  have hz' : z ∈ (complexChart N hN q).target ∧
      (complexChart N hN q).symm z ∈ (complexChart N hN r).source := by
    simpa only [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff,Set.mem_preimage] using hz
  have ht : z ∈ complexCoordinate.target ∧
      complexCoordinate.symm z ∈ (principalChart N hN q).target := by
    simpa only [complexChart_target,Set.mem_inter_iff,Set.mem_preimage] using hz'.1
  have hr : (principalChart N hN q).symm (complexCoordinate.symm z) ∈
      (principalChart N hN r).source := by
    simpa only [complexChart_source,complexChart_symm_apply] using hz'.2
  obtain ⟨g,U,hU,hzU,_,he⟩ := principalChart_transition_locally_mobius
    N hN q r (complexCoordinate.symm z) ht.2 hr
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hzV : z ∈ V := ⟨complexCoordinate.symm z,hzU,complexCoordinate_right_inv z ht.1⟩
  refine ⟨g,V,hV,hzV,?_⟩
  rintro w ⟨u,hu,rfl⟩
  simpa only [OpenPartialHomeomorph.trans_apply,complexChart_apply,
    complexChart_symm_apply,complexCoordinate_symm_coe] using he u hu

/-- Full complex smooth compatibility of every pair of actual atlas charts. -/
theorem complexChart_transition_contDiffOn (N : ℕ) (hN : 3 ≤ N)
    (q r : PrincipalSurface N) :
    ContDiffOn ℂ ∞
      (((complexChart N hN q).symm.trans (complexChart N hN r)) : ℂ → ℂ)
      ((complexChart N hN q).symm.trans (complexChart N hN r)).source := by
  intro z hz
  obtain ⟨g,V,hV,hzV,he⟩ := complexChart_transition_locally_mobius N hN q r z hz
  have ht : z ∈ (complexChart N hN q).target := hz.1
  have hm := complexMobius_contDiffAt g.val z (complexChart_target_im_pos N hN q z ht)
  have hevent :
      (((complexChart N hN q).symm.trans (complexChart N hN r)) : ℂ → ℂ) =ᶠ[𝓝 z]
        complexMobius g.val := by
    filter_upwards [hV.mem_nhds hzV] with w hw
    exact he hw
  exact (hm.congr_of_eventuallyEq hevent).contDiffWithinAt

/-- The original principal quotient, with its derived actual atlas, is a
complex one-dimensional C-infinity manifold whenever N is at least three. -/
instance instPrincipalComplexManifold (N : ℕ) [hN : Fact (3 ≤ N)] :
    IsManifold 𝓘(ℂ) ∞ (PrincipalSurface N) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ) ∞ (PrincipalSurface N)
  intro e e' he he'
  change e ∈ Set.range (complexChart N hN.out) at he
  change e' ∈ Set.range (complexChart N hN.out) at he'
  obtain ⟨q,rfl⟩ := he
  obtain ⟨r,rfl⟩ := he'
  simpa using complexChart_transition_contDiffOn N hN.out q r

/-- The SAME charts also give the genuine real C-infinity structure, with
model the two-dimensional real normed vector space of complex numbers. -/
instance instPrincipalRealManifold (N : ℕ) [hN : Fact (3 ≤ N)] :
    IsManifold 𝓘(ℝ,ℂ) ∞ (PrincipalSurface N) := by
  apply isManifold_of_contDiffOn 𝓘(ℝ,ℂ) ∞ (PrincipalSurface N)
  intro e e' he he'
  change e ∈ Set.range (complexChart N hN.out) at he
  change e' ∈ Set.range (complexChart N hN.out) at he'
  obtain ⟨q,rfl⟩ := he
  obtain ⟨r,rfl⟩ := he'
  simpa using (complexChart_transition_contDiffOn N hN.out q r).restrict_scalars ℝ

lemma complex_model_dimension : Module.finrank ℂ ℂ = 1 := by simp

lemma real_model_dimension : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex

end
end InitialGap.PrincipalSmoothAtlas20261016
