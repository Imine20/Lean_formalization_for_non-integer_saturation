import InitialGap.RadialIntegral
import InitialGap.CenteredMean

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane MeasureTheory
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016

/-- Genuine area/Fubini reduction of the actual compact cutoff integral. -/
theorem cutoff_integral_eq_radial {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x : ℍ, (cutoffSeed R I x).toReal * f (x.re, x.im) ∂halfPlaneArea) =
      ∫ t in radialParameterSet R, sinh t * (2 * π * angularMean f t) := by
  let S : Set (ℝ × ℝ) := {q | (cosh q.1 - 1) / 2 ≤ R}
  have hS : MeasurableSet S :=
    (isClosed_le (((continuous_cosh.comp continuous_fst).sub continuous_const).div_const 2)
      continuous_const).measurableSet
  have hset : polarParameterDomain ∩ S = radialParameterSet R ×ˢ Set.Ioc (-π) π := by
    ext q
    simp only [polarParameterDomain, radialParameterSet, S, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_Ioi, Set.mem_setOf_eq]
    tauto
  calc
    _ = ∫ x : ℍ, (ambientCutoff R (x.re, x.im) * f (x.re, x.im)) ∂halfPlaneArea := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by dsimp only; rw [ambientCutoff_actual])
    _ = ∫ q in polarParameterDomain,
        sinh q.1 * (ambientCutoff R (polarAmbient q) * f (polarAmbient q)) :=
      halfPlaneArea_polar_integral (fun p => ambientCutoff R p * f p)
    _ = ∫ q in polarParameterDomain,
        S.indicator (fun q => sinh q.1 * angularProfile f q.1 q.2) q := by
      apply setIntegral_congr_fun polarParameterDomain_measurable
      intro q _
      have hp := ambientPointPairI_polar q.1 q.2
      change sinh q.1 * ((if ambientPointPairI (polarAmbient q) ≤ R then 1 else 0) *
        f (polarAmbient q)) = _
      rw [hp]
      by_cases hr : (cosh q.1 - 1) / 2 ≤ R <;>
        simp [S, hr, angularProfile]
    _ = ∫ q in polarParameterDomain ∩ S, sinh q.1 * angularProfile f q.1 q.2 :=
      setIntegral_indicator hS
    _ = _ := by rw [hset]; exact radial_parameter_fubini hf hR

/-- The actual compact radial multiplier at the center for every naturally
smooth real ambient eigenfunction. All ODE and area facts are derived. -/
theorem actual_eigenfunction_cutoff_multiplier_at_I {f : ℝ × ℝ → ℝ} {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x = s * (1-s) * f (x.re, x.im)) :
    (∫ x : ℍ, (cutoffSeed R I x).toReal * f (x.re, x.im) ∂halfPlaneArea) =
      cutoffTransform R s * f (0, 1) := by
  have hh : cutoffTransform R s =
      ∫ t in radialParameterSet R, sinh t * (2 * π * angularMean (heightModel s) t) :=
    cutoff_integral_eq_radial (heightModel_contDiffOn s) hR
  rw [cutoff_integral_eq_radial hf hR, hh]
  calc
    _ = ∫ t in radialParameterSet R,
        (sinh t * (2 * π * angularMean (heightModel s) t)) * f (0, 1) := by
      apply setIntegral_congr_fun (radialParameterSet_measurable R)
      intro t ht
      dsimp only
      rw [actual_angularMean_height_comparison hs0 hs1 hf hPDE ht.1.le]
      ring
    _ = _ := integral_mul_const _ _

/-- The actual all-smooth-eigenfunction cutoff multiplier, at every genuine
upper-half-plane center and every R >= 0, with the original area normalization. -/
theorem actual_eigenfunction_cutoff_multiplier {f : ℝ × ℝ → ℝ} {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x = s * (1-s) * f (x.re, x.im)) (z : ℍ) :
    (∫ x : ℍ, (cutoffSeed R z x).toReal * f (x.re, x.im) ∂halfPlaneArea) =
      cutoffTransform R s * f (z.re, z.im) := by
  have h := actual_eigenfunction_cutoff_multiplier_at_I hs0 hs1 hR
    (affinePullback_smooth hf z) (affinePullback_eigenfunction hf hPDE z)
  have hm := (affine_measurePreserving z).integral_comp
    (affineHomeomorph z).toMeasurableEquiv.measurableEmbedding
    (fun x : ℍ => (cutoffSeed R z x).toReal * f (x.re, x.im))
  calc
    _ = ∫ x : ℍ, (cutoffSeed R z (affine z x)).toReal *
        f ((affine z x).re, (affine z x).im) ∂halfPlaneArea := hm.symm
    _ = ∫ x : ℍ, (cutoffSeed R I x).toReal *
        (f ∘ affineAmbient z) (x.re, x.im) ∂halfPlaneArea := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hk : cutoffSeed R z (affine z x) = cutoffSeed R I x := by
        simpa only [affine_I] using affine_cutoff R z I x
      dsimp only
      rw [hk]
      simp
    _ = _ := by simpa [affineAmbient] using h

end InitialGap.SphericalMultiplier20261016
