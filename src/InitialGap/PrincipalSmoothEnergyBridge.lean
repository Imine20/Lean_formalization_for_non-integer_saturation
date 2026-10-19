import InitialGap.PrincipalCompactEnergy
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open UpperHalfPlane Topology Filter IsManifold
open scoped Manifold ContDiff
namespace InitialGap.PrincipalSmoothEnergyBridge20261016
open AnalyticDensity20261016 PrincipalComplexAtlas20261016 PrincipalSmoothAtlas20261016
open PrincipalLocalHomeomorphism20261016 PrincipalCompactEnergy20261016
open PrincipalInvariantEnergy20261016

/-- Smoothness in the derived real atlas implies smoothness of the genuine
upper-half-plane pullback at EVERY lift, not just at a chosen chart section. -/
theorem contMDiff_smoothScalar (N : ℕ) [hN : Fact (3 ≤ N)]
    (f : PrincipalSurface N → ℝ) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f) :
    SmoothScalar N f := by
  intro z
  let q := principalProjection N z
  let e := complexChart N hN.out q
  have hq : q ∈ e.source := mem_complexChart_source N hN.out q
  have ht : e q ∈ e.target := e.map_source hq
  have he : e ∈ maximalAtlas 𝓘(ℝ,ℂ) ∞ (PrincipalSurface N) :=
    IsManifold.chart_mem_maximalAtlas q
  have hi := contMDiffAt_symm_of_mem_maximalAtlas he ht
  have hs : ContDiffAt ℝ ∞ (scalarLift N f) (e q) := by
    have hcomp := ((hf (e.symm (e q))).comp (e q) hi).contDiffAt
    convert hcomp using 1
    funext w
    exact congrArg f (complexChart_inverse_projection N hN.out q w).symm
  let w := principalChart N hN.out q q
  have hp : principalProjection N w = principalProjection N z := by
    rw [← principalChart_inverse N hN.out q]
    exact (principalChart N hN.out q).left_inv (mem_principalChart_source N hN.out q)
  have hrel := Quotient.exact hp
  change ∃ g : CongruenceSubgroup.Gamma N, g • z = w at hrel
  obtain ⟨g,hg⟩ := hrel
  have hm := (complexMobius_contDiffAt g.val (z : ℂ) z.im_pos).restrict_scalars ℝ
  have heq : complexMobius g.val (z : ℂ) = e q := by
    rw [mobius_actual]
    exact congrArg ((↑) : ℍ → ℂ) hg
  rw [← heq] at hs
  exact (hs.comp (z : ℂ) hm).congr_of_eventuallyEq
    (lift_comp_mobius_eventually N f g z).symm

end InitialGap.PrincipalSmoothEnergyBridge20261016
