import InitialGap.ContinuousCutoff
import InitialGap.AngularBasic

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open MeasureTheory UpperHalfPlane PositiveKernel20261016 AnalyticDensity20261016

/-- Natural ambient smoothness yields continuity on the actual upper half-plane. -/
theorem smooth_ambient_restriction_continuous {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) :
    Continuous (fun z : ℍ => f (z.re, z.im)) := by
  exact hf.continuousOn.comp_continuous (continuous_re.prodMk continuous_im)
    (fun z => z.im_pos)

/-- Integrability for every actual smooth ambient input, with no global L2 or
boundedness assumption and no multiplier certificate. -/
theorem smooth_cutoff_integrable {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    Integrable (fun x : ℍ => (cutoffSeed R z x).toReal * f (x.re, x.im)) halfPlaneArea :=
  cutoff_continuous_integrable hR z (smooth_ambient_restriction_continuous hf)

end InitialGap.SphericalMultiplier20261016
