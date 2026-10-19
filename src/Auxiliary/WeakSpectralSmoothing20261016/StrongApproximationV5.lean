import Auxiliary.WeakSpectralSmoothing20261016.GlobalL2V6
import Auxiliary.WeakSpectralSmoothing20261016.WeightedUnfoldV5
import InitialGap.PrincipalContinuousCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016
open InitialGap.PrincipalChartMeasure20261016 InitialGap.PrincipalContinuousCore20261016
open InitialGap.PrincipalLocalHomeomorphism20261016

/-- Extension outside positive radii only makes the limiting family total. -/
def regularizerAt (N : ℕ) [NeZero N] (R : ℝ) : ScalarL2 N →L[ℝ] ScalarL2 N :=
  if hR : 0 < R then regularizer N hR else 0

lemma regularizerAt_bound (N : ℕ) [NeZero N] (R : ℝ) (f : ScalarL2 N) :
    ‖regularizerAt N R f‖ ≤ ‖f‖ := by
  by_cases hR : 0 < R
  · rw [regularizerAt, dif_pos hR]
    exact regularizer_toLp_bound N hR f
  · simp [regularizerAt, hR]

def quotientAverage (N : ℕ) [NeZero N] (R : ℝ) (g : PrincipalSurface N → ℝ) (q : PrincipalSurface N) : ℝ :=
  ∫ r, kernelRow N R q r * g r ∂principalBundleMeasure N

lemma quotientAverage_bound (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (g : PrincipalSurface N →ᵇ ℝ) (q : PrincipalSurface N) :
    ‖quotientAverage N R g q‖ ≤ ‖g‖ := by
  calc
    _ ≤ ∫ r, kernelRow N R q r * ‖g‖ ∂principalBundleMeasure N := by
      apply norm_integral_le_of_norm_le
        (((kernelRow_memLp N hR q 1).integrable (by simp)).mul_const _)
      exact Filter.Eventually.of_forall (fun r => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ kernelRow N R q r from ENNReal.toReal_nonneg)]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm r) ENNReal.toReal_nonneg)
    _ = ‖g‖ := by rw [integral_mul_const, kernelRow_mass N hR q, one_mul]

lemma quotientAverage_tendsto (N : ℕ) [NeZero N]
    (g : PrincipalSurface N →ᵇ ℝ) (q : PrincipalSurface N) :
    Tendsto (fun R : ℝ => quotientAverage N R g q) (𝓝[>] 0) (𝓝 (g q)) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  induction q using Quotient.inductionOn with | h z =>
    have ht := ambientAverage_tendsto z (g.continuous.comp (principalProjection_openQuotient N).continuous)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (kernelRow_integral_unfold N hR z g.continuous.stronglyMeasurable).symm

lemma quotientAverage_measurable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (g : PrincipalSurface N →ᵇ ℝ) : StronglyMeasurable (quotientAverage N R g) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  exact (((kernelRow_joint_measurable N hR).mul
    (g.continuous.measurable.comp measurable_snd)).stronglyMeasurable).integral_prod_right'

lemma regularizer_core_ae (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (g : PrincipalSurface N →ᵇ ℝ) :
    ∀ᵐ q ∂principalBundleMeasure N,
      regularizer N hR (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g) q =
        quotientAverage N R g q := by
  filter_upwards [regularizer_ae_integral N hR
    (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g)] with q hq
  rw [hq]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (principalBundleMeasure N) ℝ g] with r hr
  rw [hr]

lemma regularizer_core_tendsto (N : ℕ) [NeZero N] (g : PrincipalSurface N →ᵇ ℝ) :
    Tendsto (fun R => regularizerAt N R
      (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g)) (𝓝[>] 0)
      (𝓝 (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g)) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  let v : ScalarL2 N := BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g
  have hi : Tendsto (fun R : ℝ => ∫ q, (quotientAverage N R g q - g q)^2 ∂principalBundleMeasure N)
      (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence
      (μ := principalBundleMeasure N) (l := 𝓝[>] (0 : ℝ))
      (F := fun R q => (quotientAverage N R g q - g q)^2) (f := fun _ => (0 : ℝ))
      (fun _ => (2*‖g‖)^2) ?_ ?_ (integrable_const _) ?_
    · simpa only [integral_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact ((quotientAverage_measurable N hR g).sub g.continuous.stronglyMeasurable).pow 2 |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact Filter.Eventually.of_forall (fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb : ‖quotientAverage N R g q - g q‖ ≤ 2*‖g‖ :=
          (norm_sub_le _ _).trans (by linarith [quotientAverage_bound N hR g q, g.norm_coe_le_norm q])
        have hh := mul_self_le_mul_self (norm_nonneg (quotientAverage N R g q - g q)) hb
        simpa only [← pow_two, Real.norm_eq_abs, sq_abs] using hh)
    · exact Filter.Eventually.of_forall (fun q => by
        have hh := ((quotientAverage_tendsto N g q).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => g q) (𝓝[>] 0) (𝓝 (g q)))).pow 2
        simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hh)

  have hs : Tendsto (fun R => ‖regularizerAt N R v - v‖^2) (𝓝[>] 0) (𝓝 0) := by
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hRp : 0 < R := hR
    rw [regularizerAt, dif_pos hRp, scalarL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (regularizer N hR v) v,
      regularizer_core_ae N hR g,
      BoundedContinuousFunction.coeFn_toLp 2 (principalBundleMeasure N) ℝ g] with q hsub hr hg
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hr, hg]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := (Real.continuous_sqrt.tendsto 0).comp hs
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hh

/-- Strong approximation on ALL of the original L2, by density and the derived contraction. -/
lemma regularizer_strong_tendsto (N : ℕ) [NeZero N] (f : ScalarL2 N) :
    Tendsto (fun R => regularizerAt N R f) (𝓝[>] 0) (𝓝 f) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  letI : (principalBundleMeasure N).Regular := principal_measure_regular N
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg⟩ := (BoundedContinuousFunction.toLp_denseRange
    (E := ℝ) (p := 2) (principalBundleMeasure N) ℝ (by norm_num)).exists_dist_lt f (show 0 < ε/4 by positivity)
  have ht := regularizer_core_tendsto N g
  have he := (Metric.tendsto_nhds.mp ht) (ε/2) (by positivity)
  filter_upwards [he] with R hR
  rw [dist_eq_norm] at hg hR ⊢
  have hb := regularizerAt_bound N R (f - BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g)
  rw [map_sub] at hb
  have htri := dist_triangle (regularizerAt N R f)
    (regularizerAt N R (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g)) f
  have htri2 := dist_triangle (regularizerAt N R (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g))
    (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g) f
  simp only [dist_eq_norm] at htri htri2
  rw [norm_sub_rev (BoundedContinuousFunction.toLp 2 (principalBundleMeasure N) ℝ g) f] at htri2
  linarith

#print axioms regularizer_strong_tendsto
end Auxiliary.WeakSpectralSmoothing20261016
