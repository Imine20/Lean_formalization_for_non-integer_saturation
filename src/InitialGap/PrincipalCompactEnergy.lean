import InitialGap.PrincipalInvariantEnergy
import InitialGap.PrincipalContinuousCore

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ContDiff
namespace InitialGap.PrincipalCompactEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalInvariantEnergy20261016 PrincipalLocalHomeomorphism20261016
open PrincipalComplexAtlas20261016 PrincipalContinuousCore20261016

/-- Smoothness of the actual scalar pullback at every upper-half-plane point. -/
def SmoothScalar (N : ℕ) (f : PrincipalSurface N → ℝ) : Prop :=
  ∀ z : ℍ, ContDiffAt ℝ ∞ (scalarLift N f) (z : ℂ)

theorem SmoothScalar.differentiable {N : ℕ} {f : PrincipalSurface N → ℝ}
    (hf : SmoothScalar N f) : DifferentiableScalar N f :=
  fun z => (hf z).differentiableAt (by simp)

theorem liftedEnergy_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Continuous (liftedEnergy N f) := by
  have hd : Continuous (fun z : ℍ => fderiv ℝ (scalarLift N f) (z : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((hf z).fderiv_right (m := 0) (by simp)).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have hg : Continuous (fun z : ℍ => gradientCoordinates (fderiv ℝ (scalarLift N f) (z : ℂ))) := by
    unfold gradientCoordinates
    exact (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).add
      ((Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).mul continuous_const)
  exact (UpperHalfPlane.continuous_im.pow 2).mul (Complex.continuous_normSq.comp hg)

theorem energyDensity_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Continuous (energyDensity N f hf.differentiable) := by
  apply (principalProjection_openQuotient N).isQuotientMap.continuous_iff.mpr
  exact liftedEnergy_continuous N f hf

/-- Outside scalar support the actual coordinate differential vanishes. -/
theorem liftedEnergy_eq_zero_off_support (N : ℕ) (f : PrincipalSurface N → ℝ)
    (z : ℍ) (hz : principalProjection N z ∉ tsupport f) : liftedEnergy N f z = 0 := by
  have he : f =ᶠ[𝓝 (principalProjection N z)] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have ht : (z : ℂ) ∈ complexCoordinate.target := by
    rw [complexCoordinate_target]
    exact ⟨z,rfl⟩
  have hcont : ContinuousAt (fun w : ℂ => principalProjection N (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
    (principalProjection_openQuotient N).continuous.continuousAt.comp
      (complexCoordinate.symm.continuousAt ht)
  have hcont' : Tendsto (fun w : ℂ => principalProjection N (UpperHalfPlane.ofComplex w))
      (𝓝 (z : ℂ)) (𝓝 (principalProjection N z)) := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hcont.tendsto
  have hl : scalarLift N f =ᶠ[𝓝 (z : ℂ)] (fun _ => 0) := he.comp_tendsto hcont' 
  have hd : fderiv ℝ (scalarLift N f) (z : ℂ) = 0 := by
    rw [hl.fderiv_eq]
    simp
  simp [liftedEnergy, hd, gradientCoordinates, cotangentNormSq]

theorem energyDensity_hasCompactSupport (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (hc : HasCompactSupport f) :
    HasCompactSupport (energyDensity N f hf) := by
  apply hc.mono'
  intro q hq
  by_contra hn
  apply hq
  induction q using Quotient.inductionOn with
  | h z => exact liftedEnergy_eq_zero_off_support N f z hn

/-- Compact smooth scalar energy is integrable for the unchanged canonical measure. -/
theorem compact_energy_integrable (N : ℕ) [NeZero N] (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    Integrable (energyDensity N f hf.differentiable) (principalBundleMeasure N) := by
  letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
  exact (energyDensity_continuous N f hf).integrable_of_hasCompactSupport
    (energyDensity_hasCompactSupport N f hf.differentiable hc)

end InitialGap.PrincipalCompactEnergy20261016

namespace InitialGap.PrincipalCompactEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalInvariantEnergy20261016 PrincipalContinuousCore20261016

/-- The hyperbolic gradient length, descended using the invariant local energy. -/
def gradientLength (N : ℕ) (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f) :
    PrincipalSurface N → ℝ := fun q => Real.sqrt (energyDensity N f hf q)

theorem gradientLength_sq (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (q : PrincipalSurface N) :
    gradientLength N f hf q ^ 2 = energyDensity N f hf q :=
  Real.sq_sqrt (energyDensity_nonneg N f hf q)

/-- The length of the actual hyperbolic gradient is in canonical scalar L²
for compactly supported smooth scalar functions. -/
theorem compact_gradientLength_memLp (N : ℕ) [NeZero N] (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    MemLp (gradientLength N f hf.differentiable) 2 (principalBundleMeasure N) := by
  letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
  have hcont : Continuous (gradientLength N f hf.differentiable) :=
    Real.continuous_sqrt.comp (energyDensity_continuous N f hf)
  have hsupport : HasCompactSupport (gradientLength N f hf.differentiable) := by
    apply (energyDensity_hasCompactSupport N f hf.differentiable hc).comp_left
    exact Real.sqrt_zero
  exact hcont.memLp_of_hasCompactSupport hsupport

/-- Extended energy is finite on the actual compact smooth scalar domain. -/
theorem compact_dirichletEnergy_lt_top (N : ℕ) [NeZero N] (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    dirichletEnergy N f hf.differentiable < ⊤ := by
  unfold dirichletEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal (compact_energy_integrable N f hf hc)
    (ae_of_all _ (energyDensity_nonneg N f hf.differentiable))]
  exact ENNReal.ofReal_lt_top

end InitialGap.PrincipalCompactEnergy20261016
