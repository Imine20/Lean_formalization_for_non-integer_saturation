import InitialGap.ScalarCutoff
import Mathlib.Topology.Order.Compact

/-! Integrability of the genuine cutoff against arbitrary continuous functions.
This uses properness of the actual hyperbolic upper half-plane. -/
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open MeasureTheory UpperHalfPlane
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016

def cutoffRegion (R : ℝ) (z : ℍ) : Set ℍ := {x | pointPair z x ≤ R}

theorem cutoffRegion_isCompact {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    IsCompact (cutoffRegion R z) := by
  have hc : Continuous (pointPair z) := by
    have he : pointPair z = fun x => (Real.cosh (dist z x) - 1) / 2 :=
      funext (pointPair_eq z)
    rw [he]
    fun_prop
  have hclosed : IsClosed (cutoffRegion R z) := isClosed_le hc continuous_const
  have hA : 0 < 4 * R + 4 := by linarith
  apply (isCompact_closedBall z |Real.log (4 * R + 4)|).of_isClosed_subset hclosed
  intro x hx
  have hp : pointPair z x ≤ R := hx
  rw [pointPair_eq] at hp
  have hcosh : Real.cosh (dist z x) ≤ Real.cosh (Real.log (4 * R + 4)) := by
    rw [Real.cosh_log hA]
    have hi := inv_pos.mpr hA
    linarith
  have hd := Real.cosh_le_cosh.mp hcosh
  simpa only [Metric.mem_closedBall, dist_comm, abs_of_nonneg dist_nonneg] using hd

/-- Local compactness suffices; no global boundedness or L2 hypothesis. -/
theorem cutoff_continuous_integrable {R : ℝ} (hR : 0 ≤ R) (z : ℍ)
    {f : ℍ → ℝ} (hf : Continuous f) :
    Integrable (fun x => (cutoffSeed R z x).toReal * f x) halfPlaneArea := by
  obtain ⟨C, hC⟩ := (cutoffRegion_isCompact hR z).bddAbove_image hf.norm.continuousOn
  have hi : Integrable (fun x => (cutoffSeed R z x).toReal) halfPlaneArea :=
    integrable_toReal_of_lintegral_ne_top (cutoffSeed_measurable R z).aemeasurable
      (cutoff_seed_integral_ne_top hR z)
  refine (hi.mul_const (max C 0)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact ((cutoffSeed_measurable R z).ennreal_toReal.mul hf.measurable).aestronglyMeasurable
  · intro x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hx : pointPair z x ≤ R
    · exact mul_le_mul_of_nonneg_left
        ((hC (Set.mem_image_of_mem (fun x => ‖f x‖) hx)).trans (le_max_left C 0))
        ENNReal.toReal_nonneg
    · simp [cutoffSeed, radialSeed, hx]

end InitialGap.SphericalMultiplier20261016
