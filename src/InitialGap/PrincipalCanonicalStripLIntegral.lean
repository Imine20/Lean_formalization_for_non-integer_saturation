import InitialGap.PrincipalCanonicalStrip

/-! Nonnegative integral transport for the unchanged canonical half-plane area. -/
noncomputable section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace InitialGap.PrincipalCanonicalStripLIntegral20261016
open AnalyticDensity20261016 PrincipalSheetHardy20261016 PrincipalCanonicalStrip20261016

lemma halfPlaneArea_setLIntegral (s : Set ℍ) (F : ℂ → ℝ≥0∞) :
    (∫⁻ z in s, F (z : ℂ) ∂halfPlaneArea) =
      ∫⁻ z in (fun z : ℍ => (z : ℂ)) '' s, F z ∂(volume.withDensity areaWeight) := by
  rw [halfPlaneArea, halfPlane_embedding.restrict_comap,
    ← halfPlane_embedding.lintegral_map, halfPlane_embedding.map_comap,
    Measure.restrict_restrict halfPlane_embedding.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _)]

/-- This uses the actual comap density and the genuine measure-preserving coordinate
map; no integrand measurability certificate is required for this equality. -/
theorem fdBand_lintegral_eq_rectangle (a b : ℝ) (ha : 1 ≤ a) (F : ℂ → ℝ≥0∞) :
    (∫⁻ z in fdBand a b, F (z : ℂ) ∂halfPlaneArea) =
      ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ENNReal.ofReal (1 / p.2 ^ 2) * F (stripCoordinate p) ∂(volume.prod volume) := by
  rw [halfPlaneArea_setLIntegral, fdBand_image a b ha,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
      areaWeight_measurable F
      (stripCoordinate_measurableEmbedding.measurableSet_image.mpr
        (measurableSet_Icc.prod measurableSet_Icc))
      (Filter.Eventually.of_forall (fun z => ENNReal.ofReal_lt_top)),
    ← stripCoordinate_measurePreserving.setLIntegral_comp_emb
      stripCoordinate_measurableEmbedding]
  apply setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  change areaWeight (stripCoordinate p) * F (stripCoordinate p) = _
  rw [areaWeight, stripCoordinate_im]

/-- A technical conversion used after actual compact-rectangle integrability has
been derived. Its hypotheses concern a generic integrand, not a Hardy inequality. -/
theorem fdBand_ofReal_lintegral_eq_rectangle (a b : ℝ) (ha : 1 ≤ a) (F : ℂ → ℝ)
    (hI : IntegrableOn (fun p => F (stripCoordinate p) / p.2 ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) (volume.prod volume))
    (hn : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, 0 ≤ F (stripCoordinate p)) :
    (∫⁻ z in fdBand a b, ENNReal.ofReal (F (z : ℂ)) ∂halfPlaneArea) =
      ENNReal.ofReal (CuspHardy.rectangleIntegral 1 a b
        (fun p => F (stripCoordinate p) / p.2 ^ 2)) := by
  rw [fdBand_lintegral_eq_rectangle a b ha (fun z => ENNReal.ofReal (F z))]
  unfold CuspHardy.rectangleIntegral
  rw [ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact div_nonneg (hn p hp) (sq_nonneg _))]
  apply setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  change ENNReal.ofReal (1 / p.2 ^ 2) * ENNReal.ofReal (F (stripCoordinate p)) =
    ENNReal.ofReal (F (stripCoordinate p) / p.2 ^ 2)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end InitialGap.PrincipalCanonicalStripLIntegral20261016
