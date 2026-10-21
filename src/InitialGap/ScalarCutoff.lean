import InitialGap.HeightLaplacian
import InitialGap.CutoffHeightBox
import InitialGap.SeedArea

open MeasureTheory UpperHalfPlane
open scoped ENNReal
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016

/-- The scalar transform of the actual kernel, with the original area measure. -/
def cutoffTransform (R s : ℝ) : ℝ :=
  ∫ x : ℍ, (cutoffSeed R I x).toReal * x.im ^ s ∂halfPlaneArea

theorem continuous_height_power (s : ℝ) : Continuous (fun x : ℍ => x.im ^ s) :=
  UpperHalfPlane.continuous_im.rpow_const (fun x => Or.inl x.im_pos.ne')

theorem cutoff_height_weight_integrable {R : ℝ} (hR : 0 ≤ R) (s : ℝ) (z : ℍ) :
    Integrable (fun x : ℍ => (cutoffSeed R z x).toReal * x.im ^ s) halfPlaneArea := by
  let a := z.im / (2+4*R)
  let b := (2+4*R)*z.im
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let C := a ^ s + b ^ s
  have hC : 0 ≤ C := add_nonneg (Real.rpow_nonneg ha.le s) (Real.rpow_nonneg hb.le s)
  have hi : Integrable (fun x => (cutoffSeed R z x).toReal) halfPlaneArea :=
    integrable_toReal_of_lintegral_ne_top (cutoffSeed_measurable R z).aemeasurable
      (cutoff_seed_integral_ne_top hR z)
  refine (hi.mul_const C).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact ((cutoffSeed_measurable R z).ennreal_toReal.mul
      (continuous_height_power s).measurable).aestronglyMeasurable
  · intro x
    have hnon : 0 ≤ (cutoffSeed R z x).toReal * x.im ^ s := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    by_cases hx : pointPair z x ≤ R
    · have hbounds := cutoff_height_bounds hR z x hx
      have hpow : x.im ^ s ≤ C := by
        by_cases hs : 0 ≤ s
        · exact (Real.rpow_le_rpow x.im_pos.le hbounds.2 hs).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg ha.le s))
        · exact (Real.rpow_le_rpow_of_nonpos ha hbounds.1 (le_of_not_ge hs)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hb.le s))
      exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
    · simp [cutoffSeed, radialSeed, hx]

theorem cutoffTransform_nonneg (R s : ℝ) : 0 ≤ cutoffTransform R s := by
  apply integral_nonneg
  intro x
  positivity

theorem cutoffTransform_integrable {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    Integrable (fun x : ℍ => (cutoffSeed R I x).toReal * x.im ^ s) halfPlaneArea :=
  cutoff_height_weight_integrable hR s I

def heightBox (R : ℝ) : Set ℍ :=
  {w | w.re ∈ Set.Icc (-R) R ∧ w.im ∈ Set.Icc R (2*R)}

lemma heightBox_measurable (R : ℝ) : MeasurableSet (heightBox R) :=
  (measurableSet_Icc.preimage continuous_re.measurable).inter
    (measurableSet_Icc.preimage continuous_im.measurable)

lemma heightBox_image {R : ℝ} (hR : 0 < R) :
    (fun z : ℍ => (z : ℂ)) '' heightBox R =
      Complex.measurableEquivRealProd.symm '' (Set.Icc (-R) R ×ˢ Set.Icc R (2*R)) := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨(w.re,w.im), hw, ?_⟩
    apply Complex.ext <;> rfl
  · rintro ⟨p,hp,rfl⟩
    have him : 0 < (Complex.measurableEquivRealProd.symm p).im := hR.trans_le hp.2.1
    exact ⟨⟨Complex.measurableEquivRealProd.symm p,him⟩, hp, rfl⟩

lemma heightBox_area_lower {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal (1/2 : ℝ) ≤ halfPlaneArea (heightBox R) := by
  have hR0 : 0 < R := by linarith
  rw [halfPlaneArea_apply _ (heightBox_measurable R), heightBox_image hR0,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change ENNReal.ofReal (1/2 : ℝ) ≤ ∫⁻ p : ℝ × ℝ in
    Set.Icc (-R) R ×ˢ Set.Icc R (2*R), ENNReal.ofReal (1/p.2^2) ∂(volume.prod volume)
  calc
    _ = ∫⁻ p : ℝ × ℝ in Set.Icc (-R) R ×ˢ Set.Icc R (2*R),
        ENNReal.ofReal (1/(4*R^2)) ∂(volume.prod volume) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Icc]
      rw [show R - -R = 2*R by ring, show 2*R-R = R by ring]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      apply setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      have hp0 : 0 < p.2 := hR0.trans_le hp.2.1
      apply one_div_le_one_div_of_le (sq_pos_of_pos hp0)
      nlinarith [hp.2.2]


/-- A lower bound for the real actual kernel integral, including its finiteness proof. -/
theorem cutoffTransform_lower {R s : ℝ} (hR : 1 ≤ R) (hs : 0 ≤ s) :
    (1/2 : ℝ) * R ^ s ≤ cutoffTransform R s := by
  have hR0 : 0 ≤ R := by linarith
  have hpow : 0 ≤ R ^ s := Real.rpow_nonneg hR0 s
  apply (ENNReal.ofReal_le_ofReal_iff (cutoffTransform_nonneg R s)).mp
  rw [cutoffTransform, ofReal_integral_eq_lintegral_ofReal
    (cutoffTransform_integrable hR0 s) (Filter.Eventually.of_forall (fun x => by positivity))]
  calc
    ENNReal.ofReal ((1/2 : ℝ) * R ^ s) =
        ENNReal.ofReal (R ^ s) * ENNReal.ofReal (1/2 : ℝ) := by
      rw [ENNReal.ofReal_mul (by norm_num), mul_comm]
    _ ≤ ENNReal.ofReal (R ^ s) * halfPlaneArea (heightBox R) :=
      mul_le_mul_right (heightBox_area_lower hR) _
    _ = ∫⁻ x : ℍ in heightBox R, ENNReal.ofReal (R ^ s) ∂halfPlaneArea := by simp
    _ ≤ ∫⁻ x : ℍ in heightBox R,
        ENNReal.ofReal ((cutoffSeed R I x).toReal * x.im ^ s) ∂halfPlaneArea := by
      apply setLIntegral_mono' (heightBox_measurable R)
      intro x hx
      have hseed := CutoffHeightBox20261016.cutoffSeed_eq_one_of_scaled_height_box
        hR I x (by simpa using (abs_le.mpr hx.1))
        (by simpa using hx.2.1) (by simpa using hx.2.2)
      rw [hseed, ENNReal.toReal_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR0 hx.2.1 hs)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end InitialGap.SphericalMultiplier20261016
