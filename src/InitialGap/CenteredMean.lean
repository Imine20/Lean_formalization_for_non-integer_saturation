import InitialGap.HeightMean
import InitialGap.AffinePDE

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open UpperHalfPlane

/-- The actual polar angular mean at every center for every naturally smooth
ambient eigenfunction. This is an angular identity, not a cutoff-area multiplier. -/
theorem actual_centered_angularMean_height_comparison {f : ℝ × ℝ → ℝ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x = s * (1-s) * f (x.re, x.im))
    (z : ℍ) {t : ℝ} (ht : 0 ≤ t) :
    angularMean (f ∘ affineAmbient z) t = f (z.re, z.im) * angularMean (heightModel s) t := by
  simpa [affineAmbient] using actual_angularMean_height_comparison hs0 hs1
    (affinePullback_smooth hf z) (affinePullback_eigenfunction hf hPDE z) ht

end InitialGap.SphericalMultiplier20261016
