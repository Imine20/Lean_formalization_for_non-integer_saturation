import InitialGap.RadialGeometry

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.RadialRows20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
noncomputable section
open Classical

lemma general_rectangle_area (a b c : ℝ) (hc : 0 < c) :
    (∫⁻ z in Complex.measurableEquivRealProd.symm ''
      (Set.Icc a b ×ˢ Set.Ioi c), areaWeight z) =
      ENNReal.ofReal (b-a) * ENNReal.ofReal (1/c) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫⁻ p : ℝ × ℝ in Set.Icc a b ×ˢ Set.Ioi c,
    ENNReal.ofReal (1/p.2^2) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [Prod.snd]
  rw [tail_area c hc]
  simp [Real.volume_Icc, mul_comm]

/-- Explicit finite seed area bound from the proved support rectangle. -/
theorem cutoff_seed_area_bound {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    (∫⁻ w, cutoffSeed R z w ∂halfPlaneArea) ≤
      ENNReal.ofReal (2*((2+4*R)*z.im)) * ENNReal.ofReal (2*(2+4*R)/z.im) := by
  let A := (2+4*R)*z.im
  let c := z.im/(2*(2+4*R))
  have hc : 0 < c := by dsimp [c]; positivity
  let s := {w : ℍ | pointPair z w ≤ R}
  have hs : MeasurableSet s := measurableSet_le (pointPair_measurable z) measurable_const
  have he : cutoffSeed R z = s.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext w
    simp [cutoffSeed, radialSeed, s, Set.indicator_apply]
  rw [he, lintegral_indicator hs]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [halfPlaneArea_apply s hs]
  calc
    _ ≤ ∫⁻ w in Complex.measurableEquivRealProd.symm ''
        (Set.Icc (z.re-A) (z.re+A) ×ˢ Set.Ioi c), areaWeight w := by
      apply lintegral_mono_set
      rintro v ⟨w,hw,rfl⟩
      have hb := cutoff_rectangle hR z w hw
      refine ⟨(w.re,w.im), ⟨?_, ?_⟩, ?_⟩
      · have hh := abs_le.mp hb.1
        constructor <;> dsimp [A] at * <;> linarith
      · change c < w.im
        have hp : 0 < z.im/(2+4*R) := by positivity
        have hec : c = (z.im/(2+4*R))/2 := by dsimp [c]; rw [div_mul_eq_div_div]; ring
        rw [hec]
        linarith [hb.2.1]
      · apply Complex.ext <;> rfl
    _ = _ := by
      rw [general_rectangle_area _ _ _ hc]
      congr 1
      · congr 1
        dsimp [A]
        ring
      · congr 1
        dsimp [c]
        field_simp

lemma cutoff_seed_integral_ne_top {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    (∫⁻ w, cutoffSeed R z w ∂halfPlaneArea) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (cutoff_seed_area_bound hR z)

end
end InitialGap.RadialRows20261016
