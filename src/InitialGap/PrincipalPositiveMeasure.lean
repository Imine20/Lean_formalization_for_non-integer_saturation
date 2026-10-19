import InitialGap.PrincipalChartMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory UpperHalfPlane Topology
open scoped ENNReal
namespace InitialGap.PrincipalPositiveMeasure20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016
open PrincipalLocalHomeomorphism20261016 PrincipalChartMeasure20261016
noncomputable section

/-- Actual hyperbolic area is positive on every nonempty open half-plane set. -/
theorem halfPlaneArea_open_pos (U : Set ℍ) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < halfPlaneArea U := by
  have hm : Measurable areaWeight := by unfold areaWeight; fun_prop
  have ho : IsOpen (((↑) : ℍ → ℂ) '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hn : ((((↑) : ℍ → ℂ) '' U) : Set ℂ).Nonempty := hne.image _
  apply pos_iff_ne_zero.mpr
  intro hz
  rw [halfPlaneArea, halfPlane_embedding.comap_apply] at hz
  have hz' := (withDensity_apply_eq_zero hm).mp hz
  have he : {z : ℂ | areaWeight z ≠ 0} ∩ (((↑) : ℍ → ℂ) '' U) =
      (((↑) : ℍ → ℂ) '' U) := by
    ext z
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      obtain ⟨w,hw,rfl⟩ := h
      change ENNReal.ofReal (1 / w.im ^ 2) ≠ 0
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  rw [he] at hz'
  exact ho.measure_ne_zero volume hn hz'

/-- Every actual nonempty open subset of the original quotient has positive
canonical mass, derived from its genuine local injective chart and area law. -/
theorem principal_open_pos (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (V : Set (PrincipalSurface N)) (hV : IsOpen V) (hne : V.Nonempty) :
    0 < principalBundleMeasure N V := by
  obtain ⟨q,hqV⟩ := hne
  let e := principalChart N hN q
  have hq : q ∈ e.source := mem_principalChart_source N hN q
  have hproj : principalProjection N (e q) = q := by
    rw [← principalChart_inverse N hN q]
    exact e.left_inv hq
  let B : Set ℍ := e.target ∩ (principalProjection N) ⁻¹' V
  have hB : IsOpen B := e.open_target.inter
    (hV.preimage (principalProjection_openQuotient N).continuous)
  have hneB : B.Nonempty := ⟨e q,e.map_source hq,by simpa only [Set.mem_preimage,hproj] using hqV⟩
  have hpos := halfPlaneArea_open_pos B hB hneB
  have harea := principal_chart_area N hN q B hB.measurableSet Set.inter_subset_left
  rw [← harea] at hpos
  apply hpos.trans_le
  apply measure_mono
  rintro x ⟨z,hz,rfl⟩
  exact hz.2

instance principalOpenPositive (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)] :
    (principalBundleMeasure N).IsOpenPosMeasure :=
  ⟨fun V hV hne => ne_of_gt (principal_open_pos N hN.out V hV hne)⟩

/-- Continuous representatives on this actual quotient are uniquely determined
by their canonical almost-everywhere class. No support certificate is supplied. -/
theorem continuous_ae_eq_iff_eq (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : PrincipalSurface N → Y} (hf : Continuous f) (hg : Continuous g) :
    f =ᵐ[principalBundleMeasure N] g ↔ f = g :=
  hf.ae_eq_iff_eq (principalBundleMeasure N) hg

end
end InitialGap.PrincipalPositiveMeasure20261016
