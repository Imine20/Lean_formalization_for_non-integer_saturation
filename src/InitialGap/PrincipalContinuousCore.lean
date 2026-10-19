import InitialGap.PrincipalChartTransport
import InitialGap.PrincipalChartTransitions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Urysohn

open MeasureTheory UpperHalfPlane Topology
open scoped ENNReal
namespace InitialGap.PrincipalContinuousCore20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016
open PrincipalProperAction20261016 PrincipalLocalHomeomorphism20261016
open PrincipalChartMeasure20261016
noncomputable section

/-- The actual open orbit projection transfers local compactness at EVERY level;
no free-action or atlas premise is needed. -/
instance principalLocallyCompact (N : ℕ) : LocallyCompactSpace (PrincipalSurface N) :=
  (principalProjection_openQuotient N).locallyCompactSpace

/-- Actual Hausdorffness and second countability give metrizability. -/
instance principalMetrizable (N : ℕ) : TopologicalSpace.MetrizableSpace (PrincipalSurface N) := by
  letI : T2Space (PrincipalSurface N) := principalSurface_t2 N
  infer_instance

/-- The existing canonical measure has finite total mass at every nonzero level. -/
instance principalFiniteMeasure (N : ℕ) [NeZero N] : IsFiniteMeasure (principalBundleMeasure N) :=
  ⟨principal_mass_finite N⟩

/-- Regularity of the ACTUAL canonical Borel measure, derived rather than assumed. -/
theorem principal_measure_regular (N : ℕ) [NeZero N] : (principalBundleMeasure N).Regular := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  infer_instance

/-- Actual continuous compact-support approximation in scalar L2 on the SAME
principal quotient with the SAME canonical measure. No density certificate. -/
theorem exists_continuous_compact_L2_approx (N : ℕ) [NeZero N]
    (f : PrincipalSurface N → ℝ) (hf : MemLp f 2 (principalBundleMeasure N))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : PrincipalSurface N → ℝ,
      Continuous g ∧ HasCompactSupport g ∧ MemLp g 2 (principalBundleMeasure N) ∧
        eLpNorm (f-g) 2 (principalBundleMeasure N) ≤ ε := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  letI : (principalBundleMeasure N).Regular := principal_measure_regular N
  obtain ⟨g,hcompact,herr,hcontinuous,hmem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε
  exact ⟨g,hcontinuous,hcompact,hmem,herr⟩

end
end InitialGap.PrincipalContinuousCore20261016
