import InitialGap.PrincipalCutoffGradient

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter Metric
open scoped ENNReal
namespace InitialGap.PrincipalWeightedCutoff20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalChartMeasure20261016 PrincipalChartTransport20261016
open PrincipalComplexAtlas20261016

lemma areaWeight_measurable : Measurable areaWeight := by
  unfold areaWeight
  fun_prop

lemma ofComplex_measurable : Measurable (UpperHalfPlane.ofComplex : ℂ → ℍ) := by
  apply measurable_of_restrict_of_restrict_compl (s := {w : ℂ | 0 < w.im})
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  · have he : ({w : ℂ | 0 < w.im}).domRestrict UpperHalfPlane.ofComplex =
        (fun w => (⟨w.val, w.property⟩ : ℍ)) := by
      funext w
      exact UpperHalfPlane.ofComplex_apply_of_im_pos w.property
    rw [he]
    have hc : Continuous (fun w : {w : ℂ | 0 < w.im} => (⟨w.val, w.property⟩ : ℍ)) :=
      continuous_subtype_val.upperHalfPlaneMk (fun w => w.property)
    exact @Continuous.measurable _ ℍ _ _ _ _ halfPlaneMeasurableSpace halfPlaneBorelSpace _ hc
  · have he : ({w : ℂ | 0 < w.im}ᶜ).domRestrict UpperHalfPlane.ofComplex =
        (fun _ => Classical.choice (inferInstance : Nonempty ℍ)) := by
      funext w
      exact UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt w.property)
    rw [he]
    exact measurable_const

lemma complexChart_inverse_measurable (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    Measurable (complexChart N hN q).symm :=
  (principalChart_inverse_measurable N hN q).comp ofComplex_measurable

/-- The complex image of the actual restricted half-plane area. -/
theorem chart_area_complex (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    Measure.map (fun z : ℍ => (z : ℂ))
      (halfPlaneArea.restrict (principalChart N hN q).target) =
    (volume.withDensity areaWeight).restrict (complexChart N hN q).target := by
  have hs : (fun z : ℍ => (z : ℂ)) '' (principalChart N hN q).target =
      (complexChart N hN q).target := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [complexChart_target]
      refine ⟨?_, by simpa using hz⟩
      rw [complexCoordinate_target]
      exact ⟨z, rfl⟩
    · intro hw
      rw [complexChart_target] at hw
      exact ⟨complexCoordinate.symm w, hw.2, complexCoordinate_right_inv w hw.1⟩
  have hp : (fun z : ℍ => (z : ℂ)) ⁻¹' (complexChart N hN q).target =
      (principalChart N hN q).target := by
    rw [← hs, Set.preimage_image_eq _ halfPlane_embedding.injective]
  rw [← hp, ← halfPlane_embedding.restrict_map, halfPlaneArea,
    halfPlane_embedding.map_comap, Measure.restrict_restrict,
    Set.inter_eq_self_of_subset_left]
  rw [← hs]
  · exact Set.image_subset_range _ _
  · exact (complexChart N hN q).open_target.measurableSet

/-- Exact canonical inverse-chart measure transfer in complex coordinates. -/
theorem complexChart_inverse_map (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) :
    Measure.map (complexChart N hN q).symm
      ((volume.withDensity areaWeight).restrict (complexChart N hN q).target) =
    (principalBundleMeasure N).restrict (principalChart N hN q).source := by
  rw [← chart_area_complex N hN q, Measure.map_map]
  · simpa only [Function.comp_def, complexChart_symm_apply, complexCoordinate_symm_coe]
      using principalChart_inverse_map N hN q
  · exact (complexChart_inverse_measurable N hN q)
  · exact halfPlane_embedding.measurable

/-- Lebesgue measure on the chart is absolutely continuous with respect to
its canonical hyperbolic density. This transfers a.e. representatives. -/
theorem chart_volume_ac (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    (volume : Measure ℂ).restrict (complexChart N hN q).target ≪
      (volume.withDensity areaWeight).restrict (complexChart N hN q).target := by
  rw [restrict_withDensity (complexChart N hN q).open_target.measurableSet]
  apply withDensity_absolutelyContinuous' areaWeight_measurable.aemeasurable
  apply (ae_restrict_iff' (complexChart N hN q).open_target.measurableSet).mpr
  exact ae_of_all _ fun w hw => by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact one_div_pos.mpr (sq_pos_of_pos (complexChart_target_im_pos N hN q w hw))

/-- A.e. equality is transported before forming any Euclidean L² class. -/
theorem chart_pullback_ae {E : Type*} (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) {f g : PrincipalSurface N → E}
    (hfg : f =ᵐ[principalBundleMeasure N] g) :
    (fun w => f ((complexChart N hN q).symm w)) =ᵐ[
      (volume : Measure ℂ).restrict (complexChart N hN q).target]
      (fun w => g ((complexChart N hN q).symm w)) := by
  apply (chart_volume_ac N hN q).ae_le
  have h := ae_restrict_of_ae (s := (principalChart N hN q).source) hfg
  rw [← complexChart_inverse_map N hN q] at h
  exact ae_of_ae_map (complexChart_inverse_measurable N hN q).aemeasurable h

/-- Exact nonnegative scalar transport, for arbitrary measurable integrands. -/
theorem chart_lintegral (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w in (complexChart N hN q).target,
      areaWeight w * F ((complexChart N hN q).symm w)) =
      ∫⁻ x in (principalChart N hN q).source, F x ∂principalBundleMeasure N := by
  rw [← complexChart_inverse_map N hN q,
    lintegral_map hF (complexChart_inverse_measurable N hN q),
    restrict_withDensity (complexChart N hN q).open_target.measurableSet]
  exact (lintegral_withDensity_eq_lintegral_mul _ areaWeight_measurable
    (hF.comp (complexChart_inverse_measurable N hN q))).symm

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Weighted local energy control with the exact canonical density. -/
theorem weighted_energy_le (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) (f : PrincipalSurface N → E)
    (hf : Measurable (fun x => ENNReal.ofReal (‖f x‖ ^ 2)))
    (H : ℂ → F) (C : ℝ)
    (hoff : ∀ w ∉ (complexChart N hN q).target, H w = 0)
    (hbound : ∀ w ∈ (complexChart N hN q).target,
      w.im * ‖H w‖ ≤ C * ‖f ((complexChart N hN q).symm w)‖)
    (hC : 0 ≤ C) :
    (∫⁻ w, ENNReal.ofReal (‖H w‖ ^ 2)) ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂principalBundleMeasure N := by
  let s := (complexChart N hN q).target
  have hs : MeasurableSet s := (complexChart N hN q).open_target.measurableSet
  calc
    _ ≤ ∫⁻ w, s.indicator (fun w => ENNReal.ofReal (C ^ 2) *
        (areaWeight w * ENNReal.ofReal (‖f ((complexChart N hN q).symm w)‖ ^ 2))) w := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ s
      · rw [Set.indicator_of_mem hw]
        unfold areaWeight
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg C)]
        apply ENNReal.ofReal_le_ofReal
        have hy := complexChart_target_im_pos N hN q w hw
        have hb := hbound w hw
        have hb' : ‖H w‖ ≤ C * ‖f ((complexChart N hN q).symm w)‖ / w.im :=
          (le_div_iff₀ hy).mpr (by simpa [mul_comm] using hb)
        have hh := sq_le_sq₀ (norm_nonneg (H w)) (by positivity) |>.mpr hb'
        calc
          ‖H w‖ ^ 2 ≤ (C * ‖f ((complexChart N hN q).symm w)‖ / w.im) ^ 2 := hh
          _ = C ^ 2 * (1 / w.im ^ 2 * ‖f ((complexChart N hN q).symm w)‖ ^ 2) := by ring
      · simp [Set.indicator_of_notMem hw, hoff w hw]
    _ = ENNReal.ofReal (C ^ 2) *
        ∫⁻ w in s, areaWeight w * ENNReal.ofReal (‖f ((complexChart N hN q).symm w)‖ ^ 2) := by
      rw [lintegral_indicator hs, lintegral_const_mul' _ _]
      exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C ^ 2) *
        ∫⁻ x in (principalChart N hN q).source,
          ENNReal.ofReal (‖f x‖ ^ 2) ∂principalBundleMeasure N := by
      rw [chart_lintegral N hN q _ hf]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)

section Hilbert
variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

lemma lp_energy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp E 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))]
  congr 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The energy estimate yields actual Euclidean membership and the sharp norm bound. -/
theorem weighted_memLp_norm (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) (f : Lp E 2 (principalBundleMeasure N))
    (H : ℂ → F) (hH : AEStronglyMeasurable H volume) (C : ℝ) (hC : 0 ≤ C)
    (hoff : ∀ w ∉ (complexChart N hN q).target, H w = 0)
    (hbound : ∀ w ∈ (complexChart N hN q).target,
      w.im * ‖H w‖ ≤ C * ‖f ((complexChart N hN q).symm w)‖) :
    ∃ h : MemLp H 2 volume, ‖h.toLp H‖ ≤ C * ‖f‖ := by
  have he := weighted_energy_le N hN q f
    (((Lp.stronglyMeasurable f).norm.measurable.pow_const 2).ennreal_ofReal) H C hoff hbound hC
  rw [lp_energy] at he
  have hi : Integrable (fun w => ‖H w‖ ^ 2) volume := by
    refine ⟨hH.norm.pow 2, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))).mpr
    exact he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hm := (memLp_two_iff_integrable_sq_norm hH).mpr hi
  refine ⟨hm, ?_⟩
  have heq : (∫⁻ w, ENNReal.ofReal (‖H w‖ ^ 2)) = ENNReal.ofReal (‖hm.toLp H‖ ^ 2) := by
    rw [← lp_energy]
    exact lintegral_congr_ae (hm.coeFn_toLp.fun_comp (fun z => ENNReal.ofReal (‖z‖ ^ 2))).symm
  rw [heq, ← ENNReal.ofReal_mul (sq_nonneg C)] at he
  have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  apply (sq_le_sq₀ (norm_nonneg (hm.toLp H)) (mul_nonneg hC (norm_nonneg f))).mp
  simpa [mul_pow] using hr
end Hilbert

end InitialGap.PrincipalWeightedCutoff20261016
