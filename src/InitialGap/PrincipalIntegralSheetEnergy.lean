import InitialGap.PrincipalInvariantEnergy

noncomputable section
open UpperHalfPlane
namespace InitialGap.PrincipalIntegralSheetEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalInvariantEnergy20261016

/-- The actual scalar coordinate lift on ANY integral coset sheet. -/
def integralSheetLift (N : ℕ) (f : PrincipalSurface N → ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℂ → ℝ :=
  scalarLift N f ∘ complexMobius g⁻¹

/-- Actual chain rule on a sheet, without an assumed differential witness. -/
theorem integralSheetLift_hasFDerivAt (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    HasFDerivAt (integralSheetLift N f g)
      ((fderiv ℝ (scalarLift N f) ((g⁻¹ • z : ℍ) : ℂ)).comp
        (mobiusDifferential g⁻¹ (z : ℂ))) (z : ℂ) := by
  have he : complexMobius g⁻¹ (z : ℂ) = ((g⁻¹ • z : ℍ) : ℂ) := mobius_actual g⁻¹ z
  have ht := (hf (g⁻¹ • z)).hasFDerivAt
  rw [← he] at ht
  simpa only [integralSheetLift,he] using
    ht.comp (z : ℂ) (mobius_hasFDerivAt_real g⁻¹ (z : ℂ) z.im_pos)

/-- The unchanged quotient energy equals the genuine y-squared sheet energy. -/
theorem integralSheetLift_energy (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    cotangentNormSq z (gradientCoordinates (fderiv ℝ (integralSheetLift N f g) (z : ℂ))) =
      energyDensity N f hf (bundleMap N g z) := by
  rw [(integralSheetLift_hasFDerivAt N f hf g z).fderiv, bundleMap, energyDensity_projection]
  exact scalar_energy_covariance _ g⁻¹ z

/-- The ACTUAL vertical covector component is bounded by the original sheet energy. -/
theorem integralSheetLift_vertical_sq_le (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (fderiv ℝ (integralSheetLift N f g) (z : ℂ) Complex.I)^2 ≤
      energyDensity N f hf (bundleMap N g z) / z.im^2 := by
  let D := fderiv ℝ (integralSheetLift N f g) (z : ℂ)
  have he : energyDensity N f hf (bundleMap N g z) / z.im^2 =
      Complex.normSq (gradientCoordinates D) := by
    rw [← integralSheetLift_energy N f hf g z]
    change z.im^2 * Complex.normSq (gradientCoordinates D) / z.im^2 = _
    field_simp
  rw [he]
  change (D Complex.I)^2 ≤ Complex.normSq (gradientCoordinates D)
  have hn : (D Complex.I)^2 ≤ (D 1)^2 + (D Complex.I)^2 := by
    nlinarith [sq_nonneg (D 1)]
  simpa [gradientCoordinates,Complex.normSq_apply,pow_two] using hn

end InitialGap.PrincipalIntegralSheetEnergy20261016
