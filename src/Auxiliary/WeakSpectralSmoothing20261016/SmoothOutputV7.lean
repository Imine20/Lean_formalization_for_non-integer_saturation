import Auxiliary.WeakSpectralSmoothing20261016.LogCoordinatesV3
import Auxiliary.WeakSpectralSmoothing20261016.LiftLocalIntegrabilityV2
import Auxiliary.WeakSpectralSmoothing20261016.GlobalL2V6
import Mathlib.Analysis.Convolution

set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff ENNReal
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open InitialGap.PrincipalClosedGradient20261016 InitialGap.RadialRows20261016
open InitialGap.CanonicalUnfolding20261016

/-- Genuine local support, in global Euclidean logarithmic coordinates. -/
lemma logSeed_support_uniform {R : ℝ} (hR : 0 < R) (z₀ : ℍ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      ∀ p x : ℝ × ℝ, dist (logPlane p) z₀ < 1 → x ∉ K →
        normalizedSeed R (logPlane p) (logPlane (-x)) = 0 := by
  let B := Metric.closedBall z₀ (2*(R+1)+1)
  let K := (fun w : ℍ => -logCoordinates w) '' B
  refine ⟨K, (isCompact_closedBall z₀ _).image (logCoordinates.continuous.neg), ?_⟩
  intro p x hp hx
  by_contra hn
  have hr : pointPair (logPlane p) (logPlane (-x)) < R := by
    by_contra h
    exact hn (normalizedSeed_zero hR _ _ (le_of_not_gt h))
  have hd := cutoff_dist_bound hR.le (logPlane p) (logPlane (-x)) hr.le
  have ht := dist_triangle (logPlane (-x)) (logPlane p) z₀
  have hb : logPlane (-x) ∈ B := by
    change dist (logPlane (-x)) z₀ ≤ _
    rw [dist_comm (logPlane p)] at hd
    linarith
  apply hx
  exact ⟨logPlane (-x),hb, by
    have he : logCoordinates (logPlane (-x)) = -x := logCoordinates.apply_symm_apply (-x)
    change -logCoordinates (logPlane (-x)) = x
    rw [he,neg_neg]⟩

/-- C-infinity of the actual ambient integral, for an original quotient L1 input. -/
lemma ambientAverage_log_contDiff (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    {F : PrincipalSurface N → ℝ} (hF : StronglyMeasurable F)
    (hi : Integrable F (principalBundleMeasure N)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ambientAverage R (logPlane p)
      (fun w => F (principalProjection N w))) := by
  let μ : Measure (ℝ × ℝ) := Measure.map logCoordinates halfPlaneArea
  let f : ℝ × ℝ → ℝ := fun a => F (principalProjection N (logPlane a))
  let g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun p x => normalizedSeed R (logPlane p) (logPlane (-x))
  trace "LOG_SMOOTH: local L1"
  have hf : LocallyIntegrable f μ := by
    apply (locallyIntegrable_map_homeomorph logCoordinates (f := f) (μ := halfPlaneArea)).2
    have he : f ∘ logCoordinates = fun w => F (principalProjection N w) := by
      funext w
      change F (principalProjection N (logCoordinates.symm (logCoordinates w))) = _
      rw [logCoordinates.symm_apply_apply]
    rw [he]
    exact
      lift_locallyIntegrable N hF hi
  trace "LOG_SMOOTH: joint smooth"
  have hmap : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1,-p.2)) := by
    apply ContDiff.prodMk
    · exact contDiff_fst
    · exact contDiff_snd.neg
  trace "LOG_SMOOTH: map ready"
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    change ContDiff ℝ ∞ ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normalizedSeed R (logPlane p.1) (logPlane p.2)) ∘
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1,-p.2)))
    exact (logSeed_contDiff R).comp hmap
  trace "LOG_SMOOTH: integral transport"
  have he : (fun p => ambientAverage R (logPlane p)
      (fun w => F (principalProjection N w))) =
      fun p => MeasureTheory.convolution f (g p) (ContinuousLinearMap.mul ℝ ℝ) μ 0 := by
    funext p
    rw [MeasureTheory.convolution_mul]
    dsimp [μ]
    have hm := logCoordinates.toMeasurableEquiv.measurableEmbedding.integral_map
      (μ := halfPlaneArea) (fun t => f t * g p (0-t))
    change (∫ t, f t * g p (0-t) ∂Measure.map logCoordinates halfPlaneArea) =
      ∫ w, f (logCoordinates w) * g p (0-logCoordinates w) ∂halfPlaneArea at hm
    rw [hm]
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      have hw : logPlane (logCoordinates w) = w := logCoordinates.symm_apply_apply w
      simp only [f,g,zero_sub,neg_neg,hw,mul_comm])
  trace "LOG_SMOOTH: convolution"
  rw [he]
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨K,hK,hsupport⟩ := logSeed_support_uniform hR (logPlane p₀)
  let s := {p : ℝ × ℝ | dist (logPlane p) (logPlane p₀) < 1}
  have hopen : IsOpen s := by
    apply isOpen_lt _ continuous_const
    exact logCoordinates.symm.continuous.dist continuous_const
  have hp₀ : p₀ ∈ s := by simp [s]
  have hconv := MeasureTheory.contDiffOn_convolution_right_with_param_comp
    (ContinuousLinearMap.mul ℝ ℝ) (contDiffOn_const (c := (0 : ℝ × ℝ)))
    hopen hK (fun p x hp hx => hsupport p x hp hx) hf hg.contDiffOn
  exact hconv.contDiffAt (hopen.mem_nhds hp₀)


/-- The actual pointwise regularizer in the original real upper coordinates. -/
def coordinateOutput (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (f : ScalarL2 N) (p : ℝ × ℝ) : ℝ :=
  pointwiseRegularizer N hR f (principalProjection N
    (UpperHalfPlane.ofComplex (⟨p.1,p.2⟩ : ℂ)))

lemma coordinateOutput_contDiffOn (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) : ContDiffOn ℝ ∞ (coordinateOutput N hR f)
      {p : ℝ × ℝ | 0 < p.2} := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  have hi := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hs := ambientAverage_log_contDiff N hR (Lp.stronglyMeasurable f) hi
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1,Real.log p.2))
      {p : ℝ × ℝ | 0 < p.2} :=
    contDiffOn_fst.prodMk (contDiffOn_snd.log (fun p hp => ne_of_gt hp))
  apply (hs.comp_contDiffOn ht).congr
  intro p hp
  have he : logPlane (p.1,Real.log p.2) =
      UpperHalfPlane.ofComplex (⟨p.1,p.2⟩ : ℂ) := by
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
    have hz : UpperHalfPlane.ofComplex (⟨p.1,p.2⟩ : ℂ) = z :=
      UpperHalfPlane.ofComplex_apply z
    rw [hz]
    apply UpperHalfPlane.ext_re_im
    · rfl
    · exact Real.exp_log hp
  dsimp only [Function.comp_apply]
  rw [he]
  unfold coordinateOutput
  rw [pointwiseRegularizer_integral, kernelRow_integral_unfold N hR _ (Lp.stronglyMeasurable f)]

#print axioms coordinateOutput_contDiffOn

#print axioms ambientAverage_log_contDiff
end Auxiliary.WeakSpectralSmoothing20261016
