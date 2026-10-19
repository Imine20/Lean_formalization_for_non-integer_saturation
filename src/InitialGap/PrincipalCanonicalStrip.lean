import InitialGap.PrincipalSheetHardy
import InitialGap.ModularArea
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact passage from the original half-plane area to the shifted Euclidean strip.
This module proves coordinate/measure identities; quotient finite-sheet summation
and fixed compact-head estimates are separate later results. -/
noncomputable section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace InitialGap.PrincipalCanonicalStrip20261016
open AnalyticDensity20261016 PrincipalSheetHardy20261016
open CanonicalUnfolding20261016

lemma stripCoordinate_eq_translation :
    stripCoordinate = fun p : ℝ × ℝ =>
      Complex.measurableEquivRealProd.symm p + (-(1/2 : ℝ) : ℂ) := by
  funext p
  apply Complex.ext <;> simp [stripCoordinate, sub_eq_add_neg]

lemma stripCoordinate_measurableEmbedding : MeasurableEmbedding stripCoordinate := by
  rw [stripCoordinate_eq_translation]
  exact (MeasurableEquiv.addRight (-(1/2 : ℝ) : ℂ)).measurableEmbedding.comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding

lemma stripCoordinate_measurePreserving :
    MeasurePreserving stripCoordinate (volume.prod volume) volume := by
  rw [stripCoordinate_eq_translation]
  exact (measurePreserving_add_right volume (-(1/2 : ℝ) : ℂ)).comp
    Complex.volume_preserving_equiv_real_prod.symm

lemma halfPlaneArea_setIntegral (s : Set ℍ) (F : ℂ → ℝ) :
    (∫ z in s, F (z : ℂ) ∂halfPlaneArea) =
      ∫ z in (fun z : ℍ => (z : ℂ)) '' s, F z ∂(volume.withDensity areaWeight) := by
  rw [halfPlaneArea, halfPlane_embedding.restrict_comap,
    ← halfPlane_embedding.integral_map, halfPlane_embedding.map_comap,
    Measure.restrict_restrict halfPlane_embedding.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _)]

lemma stripCoordinate_setIntegral (s : Set (ℝ × ℝ)) (F : ℂ → ℝ) :
    (∫ z in stripCoordinate '' s, F z) =
      ∫ p in s, F (stripCoordinate p) ∂(volume.prod volume) := by
  have hm : (volume.restrict (stripCoordinate '' s)) =
      (volume.prod volume |>.restrict s).map stripCoordinate := by
    rw [← stripCoordinate_measurePreserving.map_eq,
      stripCoordinate_measurableEmbedding.restrict_map,
      preimage_image_eq _ stripCoordinate_measurableEmbedding.injective]
  rw [hm, stripCoordinate_measurableEmbedding.integral_map]

def fdBand (a b : ℝ) : Set ℍ :=
  {z | z ∈ ModularGroup.fd ∧ a ≤ z.im ∧ z.im ≤ b}

lemma fdBand_measurable (a b : ℝ) : MeasurableSet (fdBand a b) := by
  exact modularFD_measurable.inter
    (((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const)).measurableSet)

lemma fdBand_image (a b : ℝ) (ha : 1 ≤ a) :
    (fun z : ℍ => (z : ℂ)) '' fdBand a b =
      stripCoordinate '' (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(w.re + 1/2, w.im), ⟨?_, hw.2⟩, ?_⟩
    · have hb := abs_le.mp hw.1.2
      constructor <;> linarith
    · apply Complex.ext <;> simp [stripCoordinate]
  · rintro ⟨p, hp, rfl⟩
    have hy : 0 < p.2 := lt_of_lt_of_le zero_lt_one (ha.trans hp.2.1)
    refine ⟨UpperHalfPlane.mk (stripCoordinate p) (by simpa using hy), ?_, rfl⟩
    change (1 ≤ Complex.normSq (stripCoordinate p) ∧
      |(stripCoordinate p).re| ≤ 1/2) ∧ a ≤ (stripCoordinate p).im ∧
      (stripCoordinate p).im ≤ b
    simp only [stripCoordinate_im]
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · have h1 : 1 ≤ p.2 := ha.trans hp.2.1
      simp only [stripCoordinate, Complex.normSq_apply]
      simp
      nlinarith [sq_nonneg (p.1 - 1/2)]
    · simp [stripCoordinate, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2]

lemma areaWeight_measurable : Measurable areaWeight := by
  unfold areaWeight
  fun_prop

lemma areaWeight_toReal (z : ℂ) : (areaWeight z).toReal = 1 / z.im ^ 2 := by
  rw [areaWeight, ENNReal.toReal_ofReal (by positivity)]

/-- The original half-plane measure, including its exact density, agrees with
Lebesgue rectangle integration in the same coordinates used by the Hardy proof. -/
theorem fdBand_integral_eq_rectangle (a b : ℝ) (ha : 1 ≤ a) (F : ℂ → ℝ) :
    (∫ z in fdBand a b, F (z : ℂ) ∂halfPlaneArea) =
      CuspHardy.rectangleIntegral 1 a b
        (fun p => F (stripCoordinate p) / p.2 ^ 2) := by
  rw [halfPlaneArea_setIntegral, fdBand_image a b ha,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      areaWeight_measurable.aemeasurable
      (Filter.Eventually.of_forall (fun z => ENNReal.ofReal_lt_top)) _
      (stripCoordinate_measurableEmbedding.measurableSet_image.mpr
        (measurableSet_Icc.prod measurableSet_Icc)),
    stripCoordinate_setIntegral]
  unfold CuspHardy.rectangleIntegral
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  change (areaWeight (stripCoordinate p)).toReal * F (stripCoordinate p) =
    F (stripCoordinate p) / p.2 ^ 2
  rw [areaWeight_toReal, stripCoordinate_im]
  ring

end InitialGap.PrincipalCanonicalStrip20261016
