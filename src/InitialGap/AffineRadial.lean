import InitialGap.ScalarCutoff

open MeasureTheory UpperHalfPlane
open scoped ENNReal
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016

def affine (z x : ℍ) : ℍ :=
  ⟨⟨z.re + z.im*x.re, z.im*x.im⟩, mul_pos z.im_pos x.im_pos⟩
def affineInv (z x : ℍ) : ℍ :=
  ⟨⟨(x.re-z.re)/z.im, x.im/z.im⟩, div_pos x.im_pos z.im_pos⟩

@[simp] theorem affine_re (z x : ℍ) : (affine z x).re = z.re+z.im*x.re := rfl
@[simp] theorem affine_im (z x : ℍ) : (affine z x).im = z.im*x.im := rfl
@[simp] theorem affineInv_re (z x : ℍ) : (affineInv z x).re = (x.re-z.re)/z.im := rfl
@[simp] theorem affineInv_im (z x : ℍ) : (affineInv z x).im = x.im/z.im := rfl
@[simp] theorem affine_I (z : ℍ) : affine z I = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp

@[simp] theorem affine_left_inv (z x : ℍ) : affineInv z (affine z x) = x := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [z.im_pos.ne']
@[simp] theorem affine_right_inv (z x : ℍ) : affine z (affineInv z x) = x := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change z.re + z.im*((x.re-z.re)/z.im) = x.re
    field_simp
    <;> ring
  · change z.im*(x.im/z.im) = x.im
    field_simp

def affineHomeomorph (z : ℍ) : ℍ ≃ₜ ℍ where
  toFun := affine z
  invFun := affineInv z
  left_inv := affine_left_inv z
  right_inv := affine_right_inv z
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : ℍ => (⟨z.re+z.im*x.re,z.im*x.im⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : ℍ => (⟨(x.re-z.re)/z.im,x.im/z.im⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop

/-- Genuine invariance of the original radial parameter by coordinate algebra. -/
theorem affine_pointPair (z v w : ℍ) :
    pointPair (affine z v) (affine z w) = pointPair v w := by
  simp only [pointPair, complex_dist_sq, affine_re, affine_im]
  field_simp
  <;> ring

theorem affine_cutoff (R : ℝ) (z v w : ℍ) :
    cutoffSeed R (affine z v) (affine z w) = cutoffSeed R v w := by
  simp only [cutoffSeed, radialSeed, affine_pointPair]

/-- Ambient complex version, for the Lebesgue change of variables. -/
def affineComplex (z : ℍ) (w : ℂ) : ℂ := (z.re : ℂ) + (z.im : ℂ)*w

lemma affineComplex_actual (z x : ℍ) : affineComplex z x = (affine z x : ℂ) := by
  apply Complex.ext <;> simp [affineComplex]

lemma affineComplex_derivative (z : ℍ) (w : ℂ) :
    HasFDerivAt (affineComplex z) (complexDifferential (z.im : ℂ)) w := by
  change HasFDerivAt (fun w : ℂ => (z.re : ℂ) + (z.im : ℂ)*w) _ w
  simpa only [mul_one, complexDifferential, id_eq,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
    (((hasDerivAt_id w).const_mul (z.im : ℂ)).const_add (z.re : ℂ)).hasFDerivAt.restrictScalars ℝ

lemma affineComplex_injective (z : ℍ) : Function.Injective (affineComplex z) := by
  intro a b h
  have hm : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  exact mul_left_cancel₀ hm (add_left_cancel h)

lemma affine_density (z : ℍ) (w : ℂ) (hw : 0 < w.im) :
    ENNReal.ofReal |(complexDifferential (z.im : ℂ)).det| *
      areaWeight (affineComplex z w) = areaWeight w := by
  rw [differential_det]
  simp only [Complex.normSq_ofReal, abs_of_nonneg (mul_nonneg z.im_pos.le z.im_pos.le)]
  unfold areaWeight affineComplex
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add]
  rw [← ENNReal.ofReal_mul (mul_nonneg z.im_pos.le z.im_pos.le)]
  congr 1
  field_simp

lemma affine_change_variables (z : ℍ) (s : Set ℂ) (hs : MeasurableSet s)
    (hu : s ⊆ {w : ℂ | 0 < w.im}) (F : ℂ → ℝ≥0∞) :
    (∫⁻ w in affineComplex z '' s, areaWeight w * F w) =
      ∫⁻ w in s, areaWeight w * F (affineComplex z w) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun w _ => (affineComplex_derivative z w).hasFDerivWithinAt)
    (affineComplex_injective z).injOn]
  apply setLIntegral_congr_fun hs
  intro w hw
  dsimp only
  rw [← mul_assoc, affine_density z w (hu hw)]

/-- Preservation of the original area, proved by the ambient Jacobian. -/
theorem affine_area_image (z : ℍ) (s : Set ℍ) (hs : MeasurableSet s) :
    halfPlaneArea (affine z '' s) = halfPlaneArea s := by
  have hm : MeasurableSet (affine z '' s) :=
    (affineHomeomorph z).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs
  rw [halfPlaneArea_apply _ hm, halfPlaneArea_apply _ hs]
  have he : (fun x : ℍ => (x : ℂ)) '' (affine z '' s) =
      affineComplex z '' ((fun x : ℍ => (x : ℂ)) '' s) := by
    simp only [Set.image_image]
    congr 1
    funext x
    exact (affineComplex_actual z x).symm
  rw [he]
  simpa only [mul_one] using affine_change_variables z
    ((fun x : ℍ => (x : ℂ)) '' s) (halfPlane_embedding.measurableSet_image.mpr hs)
    (by rintro w ⟨x,hx,rfl⟩; exact x.im_pos) (fun _ => 1)

theorem affine_measurePreserving (z : ℍ) :
    MeasurePreserving (affine z) halfPlaneArea halfPlaneArea := by
  have hm : Measurable (affine z) := (affineHomeomorph z).continuous_toFun.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have h := affine_area_image z ((affine z) ⁻¹' s) (hm hs)
  have hsurj : Function.Surjective (affine z) := (affineHomeomorph z).surjective
  rw [Set.image_preimage_eq _ hsurj] at h
  exact h.symm

/-- Exact radial averaging identity for the genuine height model. -/
theorem cutoff_height_model_average {R : ℝ} (hR : 0 ≤ R) (s : ℝ) (z : ℍ) :
    (∫ x : ℍ, (cutoffSeed R z x).toReal * x.im ^ s ∂halfPlaneArea) =
      cutoffTransform R s * z.im ^ s := by
  have hi := cutoff_height_weight_integrable hR s z
  calc
    _ = ∫ x : ℍ, (cutoffSeed R z (affine z x)).toReal *
        (affine z x).im ^ s ∂halfPlaneArea := by
      symm
      exact (affine_measurePreserving z).integral_comp
        (affineHomeomorph z).toMeasurableEquiv.measurableEmbedding
        (fun x : ℍ => (cutoffSeed R z x).toReal * x.im ^ s)
    _ = ∫ x : ℍ, ((cutoffSeed R I x).toReal * x.im ^ s) * z.im ^ s
        ∂halfPlaneArea := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hk : cutoffSeed R z (affine z x) = cutoffSeed R I x := by
        simpa only [affine_I] using affine_cutoff R z I x
      dsimp only
      rw [hk, affine_im, Real.mul_rpow z.im_pos.le x.im_pos.le]
      ring
    _ = _ := by rw [integral_mul_const]; rfl

end InitialGap.SphericalMultiplier20261016
