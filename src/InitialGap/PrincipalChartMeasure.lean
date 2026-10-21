import InitialGap.PrincipalLocalHomeomorphism
import InitialGap.QuotientArea
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory UpperHalfPlane Topology
namespace InitialGap.PrincipalChartMeasure20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016
open PrincipalProperAction20261016 PrincipalLocalHomeomorphism20261016
noncomputable section

/-- Second countability of the actual principal orbit quotient. -/
instance principalSecondCountable (N : ℕ) : SecondCountableTopology (PrincipalSurface N) :=
  (principalProjection_openQuotient N).isQuotientMap.secondCountableTopology
    (principalProjection_openQuotient N).isOpenMap

/-- The existing quotient measurable structure is EXACTLY its Borel structure;
no alternate measurable surface is introduced. -/
theorem principalSurface_borelSpace (N : ℕ) : BorelSpace (PrincipalSurface N) := by
  letI : T2Space (PrincipalSurface N) := principalSurface_t2 N
  letI : PolishSpace ℍ := by
    letI : PolishSpace UpperHalfPlane.upperHalfPlaneSet :=
      UpperHalfPlane.isOpen_upperHalfPlaneSet.polishSpace
    exact (UpperHalfPlane.isEmbedding_coe.toHomeomorph.trans
      (Homeomorph.setCongr UpperHalfPlane.range_coe)).isClosedEmbedding.polishSpace
  exact Quotient.borelSpace

/-- The actually chosen chart is measurable on its true open source. -/
theorem principalChart_measurable_restrict (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    Measurable ((principalChart N hN q).source.restrict (principalChart N hN q)) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  exact (continuousOn_iff_continuous_restrict.mp
    (principalChart N hN q).continuousOn_toFun).measurable

/-- Its inverse is the original globally measurable quotient projection. -/
theorem principalChart_inverse_measurable (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    Measurable (principalChart N hN q).symm := by
  have he : ⇑(principalChart N hN q).symm = principalProjection N :=
    funext (principalChart_inverse N hN q)
  rw [he]
  exact principalProjection_measurable N

/-- The actual canonical quotient measure agrees with hyperbolic area on EVERY
measurable subset of an actual chart domain. No area-preserving chart premise. -/
theorem principal_chart_area (N : ℕ) [NeZero N] (hN : 3 ≤ N) (q : PrincipalSurface N)
    (s : Set ℍ) (hsm : MeasurableSet s) (hs : s ⊆ (principalChart N hN q).target) :
    principalBundleMeasure N (principalProjection N '' s) = halfPlaneArea s := by
  apply quotient_area_on_injective_set N hN s hsm
  intro z hz w hw he
  apply (principalChart N hN q).symm.injOn (hs hz) (hs hw)
  simpa only [principalChart_inverse] using he

end
end InitialGap.PrincipalChartMeasure20261016
