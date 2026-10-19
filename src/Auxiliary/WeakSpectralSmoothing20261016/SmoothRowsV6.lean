import Auxiliary.WeakSpectralSmoothing20261016.CompactRowsV2
import InitialGap.PrincipalCompactEnergy

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.PrincipalHyperbolicDifferential20261016 InitialGap.PrincipalSmoothAtlas20261016
open InitialGap.PrincipalInvariantEnergy20261016 InitialGap.PrincipalCompactEnergy20261016

/-- Actual smooth seed in complex coordinates, with the actual area denominator. -/
def complexNormalizedSeed (R : ℝ) (z : ℍ) (u : ℂ) : ℝ :=
  ambientSeed R z (u.re,u.im) / (∫ v, smoothSeed R z v ∂halfPlaneArea)

lemma complexNormalizedSeed_actual (R : ℝ) (z w : ℍ) :
    complexNormalizedSeed R z (w : ℂ) = normalizedSeed R z w := by
  change ambientSeed R z (w.re,w.im) / _ = _
  rw [ambientSeed_actual]
  rfl

lemma complexNormalizedSeed_contDiffAt (R : ℝ) (z w : ℍ) :
    ContDiffAt ℝ ∞ (complexNormalizedSeed R z) (w : ℂ) := by
  have hs : {p : ℝ × ℝ | 0 < p.2} ∈ 𝓝 (w.re,w.im) :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds w.im_pos
  have hh := (ambientSeed_smooth R z).contDiffAt hs
  have hp : ContDiffAt ℝ ∞ (fun u : ℂ => (u.re,u.im)) (w : ℂ) :=
    Complex.reCLM.contDiff.contDiffAt.prodMk Complex.imCLM.contDiff.contDiffAt
  exact (hh.comp (w : ℂ) hp).div_const _

lemma normalizedSeed_smul_contDiffAt (N : ℕ) (R : ℝ) (z w : ℍ)
    (h : CongruenceSubgroup.Gamma N) :
    ContDiffAt ℝ ∞ (fun u : ℂ => normalizedSeed R z (h • UpperHalfPlane.ofComplex u)) (w : ℂ) := by
  have hm : ContDiffAt ℝ ∞ (complexMobius h.val) (w : ℂ) :=
    (complexMobius_contDiffAt h.val (w : ℂ) w.im_pos).restrict_scalars ℝ
  have hseed : ContDiffAt ℝ ∞ (complexNormalizedSeed R z) (complexMobius h.val (w : ℂ)) := by
    rw [mobius_actual]
    exact complexNormalizedSeed_contDiffAt R z (h • w)
  have hs := hseed.comp (w : ℂ) hm
  apply hs.congr_of_eventuallyEq
  have ho : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [ho.mem_nhds w.im_pos] with u hu
  let v : ℍ := ⟨u,hu⟩
  have hv : (v : ℂ) = u := rfl
  dsimp only [Function.comp_apply]
  rw [← hv, mobius_actual, complexNormalizedSeed_actual, UpperHalfPlane.ofComplex_apply]
  rfl

/-- Each real quotient row is a genuine smooth scalar on the original quotient. -/
lemma kernelRow_smoothScalar (N : ℕ) {R : ℝ} (hR : 0 < R) (q : PrincipalSurface N) :
    SmoothScalar N (kernelRow N R q) := by
  induction q using Quotient.inductionOn with | h z =>
    intro w
    obtain ⟨s,hs⟩ := finsum_eventually_eq_sum (normalizedSeed_gamma_locallyFinite N hR z) w
    have hc : ContinuousAt (UpperHalfPlane.ofComplex : ℂ → ℍ) (w : ℂ) :=
      UpperHalfPlane.ofComplex.continuousAt (by
        change (w : ℂ) ∈ (fun v : ℍ => (v : ℂ)) '' Set.univ
        exact ⟨w,Set.mem_univ _,rfl⟩)
    change Tendsto (UpperHalfPlane.ofComplex : ℂ → ℍ) (𝓝 (w : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (w : ℂ))) at hc
    rw [UpperHalfPlane.ofComplex_apply] at hc
    have he : scalarLift N (kernelRow N R (principalProjection N z)) =ᶠ[𝓝 (w : ℂ)]
        fun u => ∑ h ∈ s, normalizedSeed R z (h • UpperHalfPlane.ofComplex u) := by
      have ht := Filter.Tendsto.eventually hc hs
      filter_upwards [ht] with u hu
      change kernelRow N R (principalProjection N z)
        (principalProjection N (UpperHalfPlane.ofComplex u)) = _
      rw [kernelRow_projection N hR]
      exact hu
    apply ContDiffAt.congr_of_eventuallyEq _ he
    exact ContDiffAt.sum (fun h _ => normalizedSeed_smul_contDiffAt N R z w h)

#print axioms kernelRow_smoothScalar
end Auxiliary.WeakSpectralSmoothing20261016
