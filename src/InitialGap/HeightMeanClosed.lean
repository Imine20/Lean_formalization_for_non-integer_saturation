import InitialGap.HeightMean
import InitialGap.AngularComparisonClosed

/-! SOURCE-ONLY closed spectral interval: the actual heightModel, its proved
smoothness/eigenfunction equation and the true angular mean are unchanged. -/
open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open UpperHalfPlane

/-- Both harmonic endpoints s0and1 are included, without an angular certificate. -/
theorem actual_angularMean_height_comparison_closed {f : ℝ × ℝ → ℝ} {s : ℝ}
    (hs0 : 0≤s) (hs1 : s≤1)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ z : ℍ, hyperbolicLaplacian f z=s*(1-s)*f (z.re,z.im))
    {t : ℝ} (ht : 0≤t) :
    angularMean f t=f (0,1)*angularMean (heightModel s) t := by
  exact actual_angularMean_comparison_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) hf
    (heightModel_contDiffOn s) hPDE (heightModel_eigenfunction s)
    (by simp [heightModel]) ht

end InitialGap.SphericalMultiplier20261016
