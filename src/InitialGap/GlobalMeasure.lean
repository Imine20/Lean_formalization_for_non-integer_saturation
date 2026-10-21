import InitialGap.HyperbolicMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.RingTheory.Complex

open MeasureTheory Complex UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace InitialGap.AnalyticDensity20261016
noncomputable section

def complexMobius (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0:ℂ)*z + (g 0 1:ℂ)) / ((g 1 0:ℂ)*z+(g 1 1:ℂ))

def complexDifferential (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ

lemma differential_det (w : ℂ) : (complexDifferential w).det = Complex.normSq w := by
  have he : (complexDifferential w).toLinearMap = Algebra.lmul ℝ ℂ w := by
    ext z
    simp [complexDifferential, mul_comm]
  rw [ContinuousLinearMap.det, he]
  exact Algebra.norm_complex_apply w

lemma mobius_hasDeriv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    HasDerivAt (complexMobius g) (1 / ((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ))^2) (z:ℂ) := by
  have hden : (g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp at hi hr
    have hc : (g 1 0:ℝ) = 0 := by exact_mod_cast hi.resolve_right z.im_pos.ne'
    have hd : (g 1 1:ℝ) = 0 := by simpa [hc] using hr
    have := InitialGap.integral_det g
    rw [hc,hd] at this
    norm_num at this
  have hh := (((hasDerivAt_id (z:ℂ)).const_mul (g 0 0:ℂ)).add_const (g 0 1:ℂ)).div
    (((hasDerivAt_id (z:ℂ)).const_mul (g 1 0:ℂ)).add_const (g 1 1:ℂ)) hden
  convert hh using 1
  dsimp [id_eq]
  congr 1
  simp only [id_eq]
  have hdet : (g 0 0:ℂ)*(g 1 1:ℂ)-(g 0 1:ℂ)*(g 1 0:ℂ)=1 := by
    exact_mod_cast InitialGap.integral_det g
  field_simp [hden]
  linear_combination -hdet

lemma mobius_hasFDeriv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    HasFDerivAt (complexMobius g)
      (complexDifferential (1 / ((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ))^2)) (z:ℂ) := by
  exact (mobius_hasDeriv g z).hasFDerivAt.restrictScalars ℝ

lemma mobius_actual (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    complexMobius g (z:ℂ) = (g • z : ℍ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

def areaWeight (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1/z.im^2)

lemma global_density (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    ENNReal.ofReal |(complexDifferential
      (1 / ((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ))^2)).det| *
      areaWeight (complexMobius g z) = areaWeight z := by
  rw [differential_det, abs_of_nonneg (Complex.normSq_nonneg _),
    map_div₀, map_one, map_pow, mobius_actual]
  have he : Complex.normSq ((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)) =
      denominatorSq (g 1 0) (g 1 1) z.re z.im := by
    simp [Complex.normSq_apply, denominatorSq, pow_two]
  rw [he]
  unfold areaWeight
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change 1 / denominatorSq _ _ _ _ ^ 2 * (1 / (g • z).im ^ 2) = 1 / z.im^2
  rw [actual_im]
  have hd := (actual_denominator_pos g z).ne'
  change 1 / denominatorSq _ _ _ _ ^ 2 * (1 / (z.im / denominatorSq _ _ _ _) ^ 2) = _
  field_simp

lemma mobius_injOn (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Set.InjOn (complexMobius g) {z : ℂ | 0 < z.im} := by
  intro z hz w hw he
  have h : (g • (UpperHalfPlane.mk z hz) : ℍ) = (g • (UpperHalfPlane.mk w hw) : ℍ) := by
    apply UpperHalfPlane.ext
    simpa only [← mobius_actual] using he
  have := (MulAction.injective g) h
  exact congrArg (fun z : ℍ => (z:ℂ)) this

/-- A genuine change of variables for arbitrary nonnegative integrands on any
measurable subset of the actual half-plane. -/
theorem mobius_change_variables (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (s : Set ℂ) (hs : MeasurableSet s) (hu : s ⊆ {z : ℂ | 0 < z.im})
    (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in complexMobius g '' s, areaWeight z * F z =
      ∫⁻ z in s, areaWeight z * F (complexMobius g z) := by
  let D := fun z : ℂ => complexDifferential
    (1 / ((g 1 0:ℂ)*z+(g 1 1:ℂ))^2)
  have hD : ∀ z ∈ s, HasFDerivWithinAt (complexMobius g) (D z) s z := by
    intro z hz
    exact (mobius_hasFDeriv g (UpperHalfPlane.mk z (hu hz))).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD
    ((mobius_injOn g).mono hu)]
  apply setLIntegral_congr_fun hs
  intro z hz
  dsimp only [D]
  rw [← mul_assoc]
  have hd := global_density g (UpperHalfPlane.mk z (hu hz))
  change ENNReal.ofReal |(complexDifferential (1 / ((g 1 0:ℂ)*z+(g 1 1:ℂ))^2)).det| *
    areaWeight (complexMobius g z) = areaWeight z at hd
  rw [hd]


instance halfPlaneMeasurableSpace : MeasurableSpace ℍ := borel ℍ
instance halfPlaneBorelSpace : BorelSpace ℍ := ⟨rfl⟩

lemma halfPlane_embedding : MeasurableEmbedding (fun z : ℍ => (z:ℂ)) :=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding

/-- Hyperbolic area on the actual upper half-plane, via its canonical embedding. -/
def halfPlaneArea : Measure ℍ :=
  (volume.withDensity areaWeight).comap (fun z : ℍ => (z:ℂ))

lemma halfPlaneArea_apply (s : Set ℍ) (hs : MeasurableSet s) :
    halfPlaneArea s = ∫⁻ z in (fun z : ℍ => (z:ℂ)) '' s, areaWeight z := by
  rw [halfPlaneArea, Measure.comap_apply _ halfPlane_embedding.injective
    (fun _ ht => halfPlane_embedding.measurableSet_image.mpr ht) _ hs]
  exact withDensity_apply _ (halfPlane_embedding.measurableSet_image.mpr hs)

lemma action_measurable (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Measurable (fun z : ℍ => (g • z : ℍ)) := by
  apply halfPlane_embedding.measurable_comp_iff.mp
  have hc : Measurable (fun z : ℍ => (z:ℂ)) := halfPlane_embedding.measurable
  change Measurable (fun z : ℍ => ((g • z : ℍ):ℂ))
  simp_rw [← mobius_actual, complexMobius]
  fun_prop

lemma halfPlaneArea_image (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (s : Set ℍ) (hs : MeasurableSet s) :
    halfPlaneArea ((fun z : ℍ => (g • z : ℍ)) '' s) = halfPlaneArea s := by
  have he : MeasurableEmbedding (fun z : ℍ => (g • z : ℍ)) := by
    apply MeasurableEmbedding.of_measurable_inverse (g := fun z : ℍ => (g⁻¹ • z : ℍ))
      (action_measurable g)
    · rw [Set.range_eq_univ.mpr (MulAction.surjective g)]; exact MeasurableSet.univ
    · exact action_measurable g⁻¹
    · intro z; exact inv_smul_smul g z
  rw [halfPlaneArea_apply _ (he.measurableSet_image.mpr hs), halfPlaneArea_apply _ hs]
  have himage : (fun z : ℍ => (z:ℂ)) '' ((fun z : ℍ => (g • z : ℍ)) '' s) =
      complexMobius g '' ((fun z : ℍ => (z:ℂ)) '' s) := by
    simp only [← Set.image_comp]
    congr 1
    funext z
    exact (mobius_actual g z).symm
  rw [himage]
  simpa using mobius_change_variables g ((fun z : ℍ => (z:ℂ)) '' s)
    (halfPlane_embedding.measurableSet_image.mpr hs)
    (by rintro z ⟨w,hw,rfl⟩; exact w.im_pos) (fun _ => 1)

/-- Genuine global SL₂(ℤ) invariance on ℍ; no Jacobian certificate premise. -/
theorem action_area_preserving (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    MeasurePreserving (fun z : ℍ => (g • z : ℍ)) halfPlaneArea halfPlaneArea := by
  refine ⟨action_measurable g, ?_⟩
  ext s hs
  rw [Measure.map_apply (action_measurable g) hs]
  have hi : (fun z : ℍ => (g • z : ℍ)) ''
      ((fun z : ℍ => (g • z : ℍ)) ⁻¹' s) = s :=
    Set.image_preimage_eq s (MulAction.surjective g)
  rw [← halfPlaneArea_image g _ ((action_measurable g) hs), hi]

end
end InitialGap.AnalyticDensity20261016
