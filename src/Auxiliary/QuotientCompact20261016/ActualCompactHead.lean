import Auxiliary.QuotientCompact20261016.GraphLocalization
import Auxiliary.QuotientCompact20261016.MeasureComparison
import Auxiliary.QuotientCompact20261016.CompactDomination
import InitialGap.PrincipalHilbertNonescape

noncomputable section
open Set Metric Topology MeasureTheory UpperHalfPlane
open scoped ENNReal BigOperators
namespace Auxiliary.QuotientCompact20261016
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalComplexAtlas20261016
open InitialGap.PrincipalFixedCuspCore20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalHilbertNonescape20261016
open InitialGap.PrincipalActualCutoffTransport20261016
open InitialGap.PrincipalWeightedCutoff20261016

variable (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]

def patchLowerHeight (q : PrincipalSurface N) : ℝ :=
  (chart_lower_height_exists N hN.out q _ (chartBump N hN.out q)
    (chartBump_outer N hN.out q)).choose

lemma patchLowerHeight_pos (q : PrincipalSurface N) : 0 < patchLowerHeight N q :=
  (chart_lower_height_exists N hN.out q _ (chartBump N hN.out q)
    (chartBump_outer N hN.out q)).choose_spec.1

lemma patchLowerHeight_le (q : PrincipalSurface N) :
    ∀ w ∈ closedBall (complexChart N hN.out q q) (chartBump N hN.out q).rOut,
      patchLowerHeight N q ≤ w.im :=
  (chart_lower_height_exists N hN.out q _ (chartBump N hN.out q)
    (chartBump_outer N hN.out q)).choose_spec.2

def patchDensityBound (q : PrincipalSurface N) : ℝ := 1 / (patchLowerHeight N q)^2

lemma patchDensityBound_nonneg (q : PrincipalSurface N) : 0 ≤ patchDensityBound N q :=
  one_div_nonneg.mpr (sq_nonneg _)

def chartObservation (q : PrincipalSurface N) : HilbertDomain N →L[ℝ]
    Auxiliary.LocalRellich20261016.ScalarL2
      (rectangleLower (complexChart N hN.out q q) (chartBump N hN.out q).rOut)
      (rectangleUpper (complexChart N hN.out q q) (chartBump N hN.out q).rOut) :=
  (rectangleTransport _ _).comp
    ((scalarCutoff N hN.out q _ (chartBump N hN.out q)).comp (scalarInclusion N))

lemma chartObservation_compact (q : PrincipalSurface N) : IsCompactOperator (chartObservation N q) := by
  exact localized_scalar_compact N q _ (chartBump N hN.out q) (chartBump_outer N hN.out q)
    (rectangle_width_pos _ (chartBump N hN.out q).rOut_pos)
    (rectangle_height_pos _ (chartBump N hN.out q).rOut_pos)

lemma chartObservation_norm (q : PrincipalSurface N) (u : HilbertDomain N) :
    ‖chartObservation N q u‖ =
      ‖scalarCutoff N hN.out q _ (chartBump N hN.out q) (scalarInclusion N u)‖ :=
  scalarCutoff_rectangle_norm N hN.out q _ (chartBump N hN.out q) (scalarInclusion N u)

/-- Pointwise reconstruction on each actual inner patch. Its cutoff equals one,
and the inverse chart is the original quotient projection. -/
lemma patch_reconstruction (q x : PrincipalSurface N) (hx : x ∈ chartPatch N hN.out q)
    (f : PrincipalSurface N → ℝ) :
    chartBump N hN.out q (complexChart N hN.out q x) *
      f ((complexChart N hN.out q).symm (complexChart N hN.out q x)) = f x := by
  rw [chartBump_one_on_patch N hN.out q x hx,
    (complexChart N hN.out q).left_inv hx.1,one_mul]

/-- The exact original masked norm is controlled by finitely many chart energies.
The finite cover is topological data; every density constant was derived above. -/
lemma fixedCore_energy_control (Y : ℝ) (s : Finset (PrincipalSurface N))
    (hcover : fixedCuspCore N Y ⊆ ⋃ q ∈ s, chartPatch N hN.out q)
    (u : HilbertDomain N) :
    ENNReal.ofReal (‖coreRestriction N Y (scalarInclusion N u)‖^2) ≤
      ∑ q : s, ENNReal.ofReal (patchDensityBound N q) *
        ENNReal.ofReal (‖chartObservation N q u‖^2) := by
  let v := scalarInclusion N u
  have hm : ENNReal.ofReal (‖coreRestriction N Y v‖^2) =
      ∫⁻ x in fixedCuspCore N Y, ENNReal.ofReal (‖v x‖^2) ∂principalBundleMeasure N := by
    rw [← lp_energy]
    rw [← lintegral_indicator (fixedCuspCore_measurable N Y)]
    apply lintegral_congr_ae
    filter_upwards [scalarMask_ae N _ (fixedCuspCore_measurable N Y) v] with x hx
    change ENNReal.ofReal (‖scalarMask N _ (fixedCuspCore_measurable N Y) v x‖^2) = _
    rw [hx]
    by_cases h : x ∈ fixedCuspCore N Y <;> simp [h]
  have hcov : fixedCuspCore N Y ⊆ ⋃ q : s, chartPatch N hN.out q := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩
  rw [hm]
  calc
    _ ≤ ∫⁻ x in ⋃ q : s, chartPatch N hN.out q, ENNReal.ofReal (‖v x‖^2)
        ∂principalBundleMeasure N := lintegral_mono_set hcov
    _ ≤ ∑ q : s, ∫⁻ x in chartPatch N hN.out q, ENNReal.ofReal (‖v x‖^2)
        ∂principalBundleMeasure N := by
      simpa only [tsum_fintype] using lintegral_iUnion_le
        (fun q : s => chartPatch N hN.out q) (fun x => ENNReal.ofReal (‖v x‖^2))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q _
      rw [chartObservation_norm]
      exact patch_energy_le N hN.out q _ (patchLowerHeight_pos N q) (patchLowerHeight_le N q) v

set_option maxHeartbeats 800000 in
/-- Concrete original compact-head restriction, assembled from the actual rectangle
Rellich maps, actual finite chart cover, exact measure transport, and reconstruction. -/
theorem actual_original_compact_head (Y : ℝ) :
    IsCompactOperator ((coreRestriction N Y).comp (scalarInclusion N)) := by
  obtain ⟨s,hs⟩ := fixedCore_finite_chart_cover N hN.out Y
  let B := ContinuousLinearMap.pi (fun q : s => chartObservation N q)
  let D : ℝ := ∑ q : s, patchDensityBound N q
  have hD : 0 ≤ D := Finset.sum_nonneg (fun q _ => patchDensityBound_nonneg N q)
  apply compact_of_norm_control ((coreRestriction N Y).comp (scalarInclusion N)) B
    (Real.sqrt D) (Real.sqrt_nonneg _)
  · intro u
    have he := fixedCore_energy_control N Y s hs u
    have hterm (q : s) : ‖chartObservation N q u‖^2 ≤ ‖B u‖^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (B u) q) 2
    have hsq : ‖coreRestriction N Y (scalarInclusion N u)‖^2 ≤ D * ‖B u‖^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (sq_nonneg _))).mp
      apply he.trans
      calc
        _ ≤ ∑ q : s, ENNReal.ofReal (patchDensityBound N q * ‖B u‖^2) := by
          apply Finset.sum_le_sum
          intro q _
          rw [ENNReal.ofReal_mul (patchDensityBound_nonneg N q)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hterm q)) _
        _ = ENNReal.ofReal (D * ‖B u‖^2) := by
          have hsum := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun q : s => patchDensityBound N q * ‖B u‖^2)
            (fun q _ => mul_nonneg (patchDensityBound_nonneg N q) (sq_nonneg _))
          rw [← hsum]
          apply congrArg ENNReal.ofReal
          exact (Finset.sum_mul Finset.univ (fun q : s => patchDensityBound N q) (‖B u‖^2)).symm
    have hc : (Real.sqrt D * ‖B u‖)^2 = D * ‖B u‖^2 := by
      rw [mul_pow,Real.sq_sqrt hD]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      (hsq.trans_eq hc.symm)
  · exact compact_pi _ (fun q => chartObservation_compact N q)

end Auxiliary.QuotientCompact20261016
