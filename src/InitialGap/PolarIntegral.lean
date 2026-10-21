import InitialGap.PolarArea

noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane MeasureTheory
open AnalyticDensity20261016

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _
local instance : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
  change NullSingletonClass ((volume : Measure ℝ).prod volume)
  infer_instance

theorem polarArea_integral (F : ℝ × ℝ → ℝ) :
    (∫ p in upperCoordinateDomain, (1 / p.2 ^ 2) * F p) =
      ∫ q in polarParameterDomain, sinh q.1 * F (polarAmbient q) := by
  have hi : (∫ p in polarAmbient '' polarParameterDomain, (1 / p.2 ^ 2) * F p) =
      ∫ q in polarParameterDomain, sinh q.1 * F (polarAmbient q) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume polarParameterDomain_measurable
      (fun p _ => (polarAmbient_hasFDerivAt p.1 p.2).hasFDerivWithinAt) polarAmbient_injOn]
    apply setIntegral_congr_fun polarParameterDomain_measurable
    intro p hp
    simp only [ContinuousLinearMap.det, smul_eq_mul]
    have hd : (polarDifferential p.1 p.2).toLinearMap.det =
        -sinh p.1 / polarDenom p.1 p.2 ^ 2 := by
      rw [← polarAmbient_fderiv]
      exact polarAmbient_det p.1 p.2
    rw [hd, ← mul_assoc]
    congr 1
    change |-(sinh p.1) / polarDenom p.1 p.2 ^ 2| * (1 / polarY p.1 p.2 ^ 2) = sinh p.1
    rw [← polarJacobian_eq]
    simpa only [div_eq_mul_inv, one_mul] using polar_density_cancel hp.1.le p.2
  rw [← hi, polarAmbient_image]
  apply setIntegral_congr_set
  have hn : ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ (0, 1) := by simp [ae_iff]
  filter_upwards [hn] with p hp
  apply propext
  change (p ∈ upperCoordinateDomain) ↔ (p ∈ upperCoordinateDomain ∧ p ∉ {(0, 1)})
  simp [hp]

/-- Transport from the unchanged canonical area measure to real coordinates. -/
theorem halfPlaneArea_ambient_integral (F : ℝ × ℝ → ℝ) :
    (∫ x : ℍ, F (x.re, x.im) ∂halfPlaneArea) =
      ∫ p in upperCoordinateDomain, (1 / p.2 ^ 2) * F p := by
  have hrange : Set.range (fun x : ℍ => (x : ℂ)) = {w : ℂ | 0 < w.im} := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact x.im_pos
    · intro hw
      exact ⟨⟨w, hw⟩, rfl⟩
  have hw : Measurable areaWeight := by unfold areaWeight; fun_prop
  have hs : MeasurableSet {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have he := halfPlane_embedding.integral_map (μ := halfPlaneArea) (fun w : ℂ => F (w.re, w.im))
  rw [halfPlaneArea, halfPlane_embedding.map_comap, hrange,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw.aemeasurable
      (Filter.Eventually.of_forall (fun w => ENNReal.ofReal_lt_top)) _ hs] at he
  have ht := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => (1 / p.2 ^ 2) * F p) upperCoordinateDomain
  change (∫ x : ℍ, F ((x : ℂ).re, (x : ℂ).im)
    ∂Measure.comap (fun z : ℍ => (z : ℂ)) (volume.withDensity areaWeight)) = _
  rw [← he]
  convert ht using 1
  apply setIntegral_congr_fun hs
  intro w _
  change (ENNReal.ofReal (1 / w.im ^ 2)).toReal * F (w.re, w.im) =
    (1 / w.im ^ 2) * F (w.re, w.im)
  rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr (sq_nonneg w.im))]

/-- Actual signed polar area integration for the canonical upper-half-plane measure. -/
theorem halfPlaneArea_polar_integral (F : ℝ × ℝ → ℝ) :
    (∫ x : ℍ, F (x.re, x.im) ∂halfPlaneArea) =
      ∫ q in polarParameterDomain, sinh q.1 * F (polarAmbient q) := by
  rw [halfPlaneArea_ambient_integral, polarArea_integral]

end InitialGap.SphericalMultiplier20261016
