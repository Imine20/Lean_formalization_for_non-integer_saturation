import InitialGap.PrincipalChartMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory UpperHalfPlane Topology
namespace InitialGap.PrincipalChartTransport20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalChartMeasure20261016
noncomputable section

/-- The actual inverse chart pushes restricted hyperbolic area to the actual
canonical quotient measure on its source. No measure certificate is supplied. -/
theorem principalChart_inverse_map (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) :
    Measure.map (principalChart N hN q).symm
      (halfPlaneArea.restrict (principalChart N hN q).target) =
      (principalBundleMeasure N).restrict (principalChart N hN q).source := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  let e := principalChart N hN q
  have he (z : ℍ) : e.symm z = principalProjection N z := principalChart_inverse N hN q z
  have hm : Measurable e.symm := principalChart_inverse_measurable N hN q
  ext s hs
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hs.preimage hm),Measure.restrict_apply hs]
  have hS : MeasurableSet (e.symm ⁻¹' s ∩ e.target) :=
    (hs.preimage hm).inter e.open_target.measurableSet
  have himage : principalProjection N '' (e.symm ⁻¹' s ∩ e.target) = s ∩ e.source := by
    ext z
    constructor
    · rintro ⟨w,⟨hw,ht⟩,rfl⟩
      rw [← he]
      exact ⟨hw,e.symm.map_source ht⟩
    · rintro ⟨hz,hsrc⟩
      refine ⟨e z,⟨?_,e.map_source hsrc⟩,?_⟩
      · change e.symm (e z) ∈ s
        rw [e.left_inv hsrc]
        exact hz
      · rw [← he,e.left_inv hsrc]
  calc
    halfPlaneArea (e.symm ⁻¹' s ∩ e.target) =
        principalBundleMeasure N (principalProjection N '' (e.symm ⁻¹' s ∩ e.target)) :=
      (principal_chart_area N hN q _ hS (fun _ h => h.2)).symm
    _ = principalBundleMeasure N (s ∩ e.source) := congrArg (principalBundleMeasure N) himage

/-- Genuine measure preservation between the actual restricted measures. -/
theorem principalChart_inverse_measurePreserving (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) :
    MeasurePreserving (principalChart N hN q).symm
      (halfPlaneArea.restrict (principalChart N hN q).target)
      ((principalBundleMeasure N).restrict (principalChart N hN q).source) :=
  ⟨principalChart_inverse_measurable N hN q,principalChart_inverse_map N hN q⟩

/-- The actual scalar L2 chart pullback is a linear isometry, rather than a
supplied norm-equivalence witness. -/
def principalChartPullbackL2 (N : ℕ) [NeZero N] (hN : 3 ≤ N) (q : PrincipalSurface N) :
    Lp ℝ 2 ((principalBundleMeasure N).restrict (principalChart N hN q).source) →ₗᵢ[ℝ]
      Lp ℝ 2 (halfPlaneArea.restrict (principalChart N hN q).target) :=
  Lp.compMeasurePreservingₗᵢ ℝ (principalChart N hN q).symm
    (principalChart_inverse_measurePreserving N hN q)

theorem principalChartPullbackL2_norm (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N)
    (f : Lp ℝ 2 ((principalBundleMeasure N).restrict (principalChart N hN q).source)) :
    ‖principalChartPullbackL2 N hN q f‖ = ‖f‖ :=
  (principalChartPullbackL2 N hN q).norm_map f

end
end InitialGap.PrincipalChartTransport20261016
