import InitialGap.AngularComparison

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open UpperHalfPlane

theorem heightModel_contDiffOn (s : ℝ) :
    ContDiffOn ℝ ∞ (heightModel s) upperCoordinateDomain := by
  intro p hp
  have h := heightModel_smooth s (⟨⟨p.1, p.2⟩, hp⟩ : ℍ)
  exact (h.of_le le_top).contDiffWithinAt

/-- Actual smooth eigenfunctions have the same angular mean as the actual
height model, multiplied by their value at the center. -/
theorem actual_angularMean_height_comparison {f : ℝ × ℝ → ℝ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ z : ℍ, hyperbolicLaplacian f z = s * (1-s) * f (z.re, z.im))
    {t : ℝ} (ht : 0 ≤ t) :
    angularMean f t = f (0, 1) * angularMean (heightModel s) t := by
  exact actual_angularMean_comparison (mul_pos hs0 (sub_pos.mpr hs1)) hf
    (heightModel_contDiffOn s) hPDE (heightModel_eigenfunction s)
    (by simp [heightModel]) ht

end InitialGap.SphericalMultiplier20261016
