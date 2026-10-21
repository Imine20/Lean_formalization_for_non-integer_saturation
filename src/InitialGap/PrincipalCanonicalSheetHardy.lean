import InitialGap.PrincipalCanonicalStripLIntegral

/-! The actual per-sheet inequality in the original canonical half-plane measure.
A common support endpoint is derived jointly with the inequality, and is only a
proof cutoff. It is not the fixed compact head. -/
noncomputable section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace InitialGap.PrincipalCanonicalSheetHardy20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016
open PrincipalCompactEnergy20261016 PrincipalSheetHardy20261016
open PrincipalIntegralSheetEnergy20261016 PrincipalCompactCuspCore20261016
open PrincipalCanonicalStrip20261016 PrincipalCanonicalStripLIntegral20261016

lemma integralSheetLift_coe (N : ℕ) (f : PrincipalSurface N → ℝ) (g : IntegralGroup) (z : ℍ) :
    integralSheetLift N f g (z : ℂ) = f (bundleMap N g z) := by
  simp only [integralSheetLift, Function.comp_apply, mobius_actual, scalarLift,
    UpperHalfPlane.ofComplex_apply, bundleMap]

lemma canonical_band_mass (N : ℕ) (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f)
    (g : IntegralGroup) (a b : ℝ) (ha : 1 ≤ a) :
    (∫⁻ z in fdBand a b, ENNReal.ofReal (f (bundleMap N g z) ^ 2) ∂halfPlaneArea) =
      ENNReal.ofReal (CuspHardy.rectangleIntegral 1 a b
        (fun p => sheetValue N f g p ^ 2 / p.2 ^ 2)) := by
  have hpos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hcont := (sheetValue_continuousOn_rectangle N f hf g 1 a b hpos).pow 2
  have hquot := hcont.div (continuous_snd.continuousOn.pow 2)
    (fun p hp => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hpos hp.2.1)))
  have h := fdBand_ofReal_lintegral_eq_rectangle a b ha
    (fun z => integralSheetLift N f g z ^ 2)
    (hquot.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) (fun p hp => sq_nonneg _)
  simpa only [integralSheetLift_coe, sheetValue] using h

lemma canonical_band_energy (N : ℕ) (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f)
    (g : IntegralGroup) (a b : ℝ) (ha : 1 ≤ a) :
    (∫⁻ z in fdBand a b,
      ENNReal.ofReal (energyDensity N f hf.differentiable (bundleMap N g z)) ∂halfPlaneArea) =
      ENNReal.ofReal (CuspHardy.rectangleIntegral 1 a b
        (sheetEnergyRatio N f hf.differentiable g)) := by
  have hpos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hcont := sheetEnergyRatio_continuousOn_rectangle N f hf g 1 a b hpos
  have h := fdBand_ofReal_lintegral_eq_rectangle a b ha
    (fun z => energyDensity N f hf.differentiable (bundleMap N g (UpperHalfPlane.ofComplex z)))
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (fun p hp => energyDensity_nonneg N f hf.differentiable _)
  change _ = ENNReal.ofReal (CuspHardy.rectangleIntegral 1 a b
    (fun p => energyDensity N f hf.differentiable
      (bundleMap N g (UpperHalfPlane.ofComplex (stripCoordinate p))) / p.2 ^ 2))
  simpa only [UpperHalfPlane.ofComplex_apply] using h

lemma rectangle_mass_nonneg (N : ℕ) (f : PrincipalSurface N → ℝ) (g : IntegralGroup) (a b : ℝ) :
    0 ≤ CuspHardy.rectangleIntegral 1 a b (fun p => sheetValue N f g p ^ 2 / p.2 ^ 2) := by
  exact integral_nonneg (fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rectangle_energy_nonneg (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : IntegralGroup) (a b : ℝ) :
    0 ≤ CuspHardy.rectangleIntegral 1 a b (sheetEnergyRatio N f hf g) := by
  exact integral_nonneg (fun p => div_nonneg (energyDensity_nonneg N f hf _) (sq_nonneg _))

/-- ALL analytic and endpoint hypotheses are derived from genuine quotient
smoothness and compact support. The constant is the original fixed Hardy constant. -/
theorem actual_canonical_sheet_cutoff_tail (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) (Y : ℝ) (hY : 1 ≤ Y) :
    ∃ B : ℝ, 0 < B ∧ 2*Y < B ∧
      (∀ g : IntegralGroup, ∀ z : ℍ, B ≤ z.im → f (bundleMap N g z) = 0) ∧
      ∀ g : IntegralGroup,
        (∫⁻ z in fdBand (2*Y) B, ENNReal.ofReal (f (bundleMap N g z) ^ 2) ∂halfPlaneArea) ≤
          8 * (∫⁻ z in fdBand Y B,
            ENNReal.ofReal (energyDensity N f hf.differentiable (bundleMap N g z)) ∂halfPlaneArea) +
          ENNReal.ofReal (32*CuspHardy.cutoffC^2) *
            (∫⁻ z in fdBand Y (2*Y), ENNReal.ofReal (f (bundleMap N g z) ^ 2) ∂halfPlaneArea) := by
  have hpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  obtain ⟨B,hB,hYB,hvanish⟩ := compact_support_common_endpoint N f hc Y
  refine ⟨B,hB,hYB,hvanish,?_⟩
  intro g
  have hraw := CuspHardy.rectangle_cutoff_tail 1 Y B (by norm_num) hpos hYB.le
    (sheetValue N f g) (sheetVertical N f g)
    (sheetValue_continuousOn_rectangle N f hf g 1 Y B hpos)
    (sheetVertical_continuousOn_rectangle N f hf g 1 Y B hpos)
    (fun x hx y hy => sheetValue_vertical_hasDerivAt N f hf g x y (lt_of_lt_of_le hpos hy.1))
    (by
      intro x hx
      rw [sheetValue_eq_bundleMap N f g (x,B) hB]
      exact hvanish g _ (by simpa only [UpperHalfPlane.im, UpperHalfPlane.coe_mk,
        stripCoordinate_im] using (le_refl B)))
  have hreal := hraw.trans (add_le_add
    (mul_le_mul_of_nonneg_left (rectangle_vertical_energy_le_original N f hf g 1 Y B hpos)
      (by norm_num : (0 : ℝ) ≤ 8)) le_rfl)
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (rectangle_energy_nonneg N f hf.differentiable g Y B))
      (mul_nonneg (by positivity) (rectangle_mass_nonneg N f g Y (2*Y))),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 32*CuspHardy.cutoffC^2)] at h
  rw [canonical_band_mass N f hf g (2*Y) B (by linarith),
    canonical_band_energy N f hf g Y B hY,
    canonical_band_mass N f hf g Y (2*Y) hY]
  simpa only [ENNReal.ofReal_ofNat] using h

end InitialGap.PrincipalCanonicalSheetHardy20261016
