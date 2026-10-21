import InitialGap.CanonicalCells
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

lemma complex_vertical_null (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have hm := MeasureTheory.MeasurePreserving.measure_preimage
    Complex.volume_preserving_equiv_pi
    (s := {f : Fin 2 → ℝ | f 0 = a})
    (isClosed_eq (continuous_apply 0) continuous_const).measurableSet.nullMeasurableSet
  have hz := Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 0 a
  rw [← volume_pi] at hz
  simpa using hm.trans hz

lemma complex_unit_circle_null : volume {z : ℂ | Complex.normSq z = 1} = 0 := by
  have he : {z : ℂ | Complex.normSq z = 1} = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; rw [h]; norm_num
  rw [he]
  exact Measure.addHaar_sphere volume _ _

lemma area_null_of_complex_null (s : Set ℍ) (hs : MeasurableSet s)
    (t : Set ℂ) (ht : volume t = 0) (hst : (fun z : ℍ => (z : ℂ)) '' s ⊆ t) :
    halfPlaneArea s = 0 := by
  rw [halfPlaneArea, Measure.comap_apply _ halfPlane_embedding.injective
    (fun _ hm => halfPlane_embedding.measurableSet_image.mpr hm) _ hs]
  exact withDensity_absolutelyContinuous volume areaWeight (measure_mono_null hst ht)

/-- The actual vertical sides are null for hyperbolic area. -/
theorem vertical_area_null (a : ℝ) : halfPlaneArea {z : ℍ | z.re = a} = 0 := by
  apply area_null_of_complex_null _ (isClosed_eq UpperHalfPlane.continuous_re continuous_const).measurableSet _ (complex_vertical_null a)
  rintro _ ⟨z,hz,rfl⟩
  exact hz

/-- The actual circular side is null for hyperbolic area. -/
theorem unit_arc_area_null : halfPlaneArea {z : ℍ | Complex.normSq (z : ℂ) = 1} = 0 := by
  apply area_null_of_complex_null _
    (isClosed_eq (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
      continuous_const).measurableSet _ complex_unit_circle_null
  rintro _ ⟨z,hz,rfl⟩
  exact hz

/-- The difference between closed and open modular cells has zero area. -/
theorem modular_boundary_null : halfPlaneArea (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  apply measure_mono_null (t := {z : ℍ | Complex.normSq (z : ℂ) = 1} ∪
      ({z : ℍ | z.re = 1/2} ∪ {z : ℍ | z.re = -(1/2)}))
  · intro z hz
    by_cases hn : Complex.normSq (z : ℂ) = 1
    · exact Or.inl hn
    · right
      have hfd := hz.1
      have hno := hz.2
      have hn' : 1 < Complex.normSq (z : ℂ) := lt_of_le_of_ne hfd.1 (Ne.symm hn)
      have hab : |z.re| = 1/2 := le_antisymm hfd.2 (by
        by_contra h; exact hno ⟨hn', lt_of_not_ge h⟩)
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1/2)).mp hab with h | h
      · exact Or.inl h
      · exact Or.inr h
  · exact measure_union_null unit_arc_area_null
      (measure_union_null (vertical_area_null _) (vertical_area_null _))

lemma modular_fd_ae_interior : ∀ᵐ z ∂halfPlaneArea, z ∈ ModularGroup.fd ↔ z ∈ ModularGroup.fdo := by
  have hn : ∀ᵐ z ∂halfPlaneArea, z ∉ ModularGroup.fd \ ModularGroup.fdo := by
    rw [ae_iff]
    have hs : {z : ℍ | ¬ z ∉ ModularGroup.fd \ ModularGroup.fdo} =
        ModularGroup.fd \ ModularGroup.fdo := by
      ext z
      exact not_not
    rw [hs]
    exact modular_boundary_null
  filter_upwards [hn] with z hz
  constructor
  · intro h; by_contra h'; exact hz ⟨h,h'⟩
  · intro h; exact ⟨h.1.le,h.2.le⟩

end
end InitialGap.CanonicalUnfolding20261016
