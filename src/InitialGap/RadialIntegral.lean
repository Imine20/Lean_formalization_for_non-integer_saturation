import InitialGap.PolarIntegral
import InitialGap.SmoothCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open scoped ContDiff ENNReal
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane MeasureTheory
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016

def ambientPointPairI (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + (p.2 - 1) ^ 2) / (4 * p.2)
def ambientCutoff (R : ℝ) (p : ℝ × ℝ) : ℝ := if ambientPointPairI p ≤ R then 1 else 0

theorem ambientPointPairI_actual (x : ℍ) : ambientPointPairI (x.re, x.im) = pointPair I x := by
  rw [pointPair, complex_dist_sq]
  simp only [I_re, I_im, zero_sub, neg_sq, one_mul]
  unfold ambientPointPairI
  congr 2 <;> ring

theorem ambientCutoff_actual (R : ℝ) (x : ℍ) :
    ambientCutoff R (x.re, x.im) = (cutoffSeed R I x).toReal := by
  by_cases hx : pointPair I x ≤ R <;>
    simp [ambientCutoff, ambientPointPairI_actual, cutoffSeed, radialSeed, hx]

theorem ambientPointPairI_polar (t θ : ℝ) :
    ambientPointPairI (polarAmbient (t, θ)) = (cosh t - 1) / 2 := by
  exact (ambientPointPairI_actual (polarPoint t θ)).trans (polarPoint_pointPair t θ)

def radialParameterSet (R : ℝ) : Set ℝ := {t | 0 < t ∧ (cosh t - 1) / 2 ≤ R}

@[measurability] theorem radialParameterSet_measurable (R : ℝ) : MeasurableSet (radialParameterSet R) :=
  measurableSet_Ioi.inter (isClosed_le ((continuous_cosh.sub continuous_const).div_const 2) continuous_const).measurableSet

theorem radialParameterSet_bound {R : ℝ} (hR : 0 ≤ R) {t : ℝ}
    (ht : t ∈ radialParameterSet R) : t ≤ |log (4 * R + 4)| := by
  have hA : 0 < 4 * R + 4 := by linarith
  have hcosh : cosh t ≤ cosh (log (4 * R + 4)) := by
    rw [cosh_log hA]
    have hi := inv_pos.mpr hA
    linarith [ht.2]
  simpa only [abs_of_pos ht.1] using cosh_le_cosh.mp hcosh

theorem radial_parameter_integrable {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun q : ℝ × ℝ => sinh q.1 * angularProfile f q.1 q.2)
      (radialParameterSet R ×ˢ Set.Ioc (-π) π) := by
  have hc : Continuous (fun q : ℝ × ℝ => sinh q.1 * angularProfile f q.1 q.2) :=
    (continuous_sinh.comp continuous_fst).mul (polarPullback_smooth hf).continuous
  have hi : IntegrableOn (fun q : ℝ × ℝ => sinh q.1 * angularProfile f q.1 q.2)
      (Set.Icc 0 |log (4 * R + 4)| ×ˢ Set.Icc (-π) π) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hc.continuousOn
  apply hi.mono_set
  intro q hq
  exact ⟨⟨hq.1.1.le, radialParameterSet_bound hR hq.1⟩, ⟨hq.2.1.le, hq.2.2⟩⟩

theorem angular_period_integral (f : ℝ × ℝ → ℝ) (t : ℝ) :
    (∫ θ in Set.Ioc (-π) π, angularProfile f t θ) = 2 * π * angularMean f t := by
  rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  have hp := (angularProfile_periodic f t).intervalIntegral_add_eq (-π) 0
  have he : -π + 2 * π = π := by ring
  rw [he, zero_add] at hp
  rw [hp, angularMean]
  field_simp

theorem radial_parameter_fubini {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {R : ℝ} (hR : 0 ≤ R) :
    (∫ q in radialParameterSet R ×ˢ Set.Ioc (-π) π,
      sinh q.1 * angularProfile f q.1 q.2) =
      ∫ t in radialParameterSet R, sinh t * (2 * π * angularMean f t) := by
  have hi := radial_parameter_integrable hf hR
  have hip : Integrable (fun q : ℝ × ℝ => sinh q.1 * angularProfile f q.1 q.2)
      ((volume.restrict (radialParameterSet R)).prod (volume.restrict (Set.Ioc (-π) π))) := by
    rw [Measure.prod_restrict]
    exact hi
  have h := integral_prod (fun q : ℝ × ℝ => sinh q.1 * angularProfile f q.1 q.2) hip
  rw [Measure.prod_restrict] at h
  trans ∫ t in radialParameterSet R, ∫ θ in Set.Ioc (-π) π, sinh t * angularProfile f t θ
  · exact h
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by dsimp only; rw [integral_const_mul, angular_period_integral])

end InitialGap.SphericalMultiplier20261016
