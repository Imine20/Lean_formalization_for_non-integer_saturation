import Auxiliary.QuotientCompact20261016.ChartCover
import Auxiliary.QuotientCompact20261016.RectangleTransport

noncomputable section
open Set Metric Topology MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace Auxiliary.QuotientCompact20261016
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalComplexAtlas20261016
open InitialGap.PrincipalWeightedCutoff20261016
open InitialGap.PrincipalWeightedL2Transport20261016
open InitialGap.PrincipalActualCutoffTransport20261016

/-- A strictly positive lower height is obtained from the actual compact outer ball. -/
theorem chart_lower_height_exists (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ (complexChart N hN q).target) :
    ∃ m : ℝ, 0 < m ∧ ∀ w ∈ closedBall c χ.rOut, m ≤ w.im := by
  apply (isCompact_closedBall c χ.rOut).exists_forall_le' Complex.continuous_im.continuousOn
  intro w hw
  exact complexChart_target_im_pos N hN q w (hχ hw)

def rectangleLower (c : ℂ) (r : ℝ) : Plane := (c.re-r,c.im-r)
def rectangleUpper (c : ℂ) (r : ℝ) : Plane := (c.re+r,c.im+r)

lemma closedBall_in_rectangle (c : ℂ) (r : ℝ) {w : ℂ} (hw : w ∈ closedBall c r) :
    Complex.measurableEquivRealProd w ∈
      Icc (rectangleLower c r).1 (rectangleUpper c r).1 ×ˢ
      Icc (rectangleLower c r).2 (rectangleUpper c r).2 := by
  have hn : ‖w-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hr := (Complex.abs_re_le_norm (w-c)).trans hn
  have hi := (Complex.abs_im_le_norm (w-c)).trans hn
  simp only [Complex.sub_re,Complex.sub_im,abs_le] at hr hi
  exact ⟨⟨by dsimp [rectangleLower]; linarith, by dsimp [rectangleUpper]; linarith⟩,
    ⟨by dsimp [rectangleLower]; linarith, by dsimp [rectangleUpper]; linarith⟩⟩

lemma rectangle_width_pos (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (rectangleLower c r).1 < (rectangleUpper c r).1 := by
  dsimp [rectangleLower,rectangleUpper]; linarith

lemma rectangle_height_pos (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (rectangleLower c r).2 < (rectangleUpper c r).2 := by
  dsimp [rectangleLower,rectangleUpper]; linarith

/-- Exact scalar representative supported in the concrete coordinate rectangle. -/
lemma cutoff_plane_support (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N)
    (c : ℂ) (χ : ContDiffBump c) (u : PrincipalSurface N → ℝ) :
    Function.support (fun p => weightedFn N hN q (χ : ℂ → ℝ) u (planeComplex p)) ⊆
      Icc (rectangleLower c χ.rOut).1 (rectangleUpper c χ.rOut).1 ×ˢ
      Icc (rectangleLower c χ.rOut).2 (rectangleUpper c χ.rOut).2 := by
  intro p hp
  have hχ : χ (planeComplex p) ≠ 0 := by
    intro hz
    exact hp (by simp [weightedFn,hz])
  have hs : planeComplex p ∈ closedBall c χ.rOut := by
    rw [← χ.tsupport_eq]
    exact subset_closure hχ
  exact closedBall_in_rectangle c χ.rOut hs

/-- A patch energy pulls back with the literal original hyperbolic density.
On the inner ball the actual cutoff is one; the lower height bounds the density. -/
theorem patch_energy_le (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) (m : ℝ) (hm : 0 < m)
    (hheight : ∀ w ∈ closedBall (complexChart N hN q q) (chartBump N hN q).rOut, m ≤ w.im)
    (u : Lp ℝ 2 (principalBundleMeasure N)) :
    (∫⁻ x in chartPatch N hN q, ENNReal.ofReal (‖u x‖ ^ 2) ∂principalBundleMeasure N) ≤
      ENNReal.ofReal (1/m^2) * ENNReal.ofReal
        (‖scalarCutoff N hN q (complexChart N hN q q) (chartBump N hN q) u‖ ^ 2) := by
  letI : BorelSpace (PrincipalSurface N) :=
    InitialGap.PrincipalChartMeasure20261016.principalSurface_borelSpace N
  let e := complexChart N hN q
  let χ := chartBump N hN q
  let F : PrincipalSurface N → ℝ≥0∞ :=
    (chartPatch N hN q).indicator (fun x => ENNReal.ofReal (‖u x‖ ^ 2))
  have hF : Measurable F :=
    (((Lp.stronglyMeasurable u).norm.measurable.pow_const 2).ennreal_ofReal).indicator
      (chartPatch_open N hN q).measurableSet
  have he : (∫⁻ x in chartPatch N hN q, ENNReal.ofReal (‖u x‖ ^ 2) ∂principalBundleMeasure N) =
      ∫⁻ w in e.target, areaWeight w * F (e.symm w) := by
    rw [chart_lintegral N hN q F hF]
    rw [lintegral_indicator (chartPatch_open N hN q).measurableSet]
    rw [Measure.restrict_restrict (chartPatch_open N hN q).measurableSet]
    have hsub : chartPatch N hN q ⊆
        (InitialGap.PrincipalLocalHomeomorphism20261016.principalChart N hN q).source := by
      intro x hx
      simpa only [complexChart_source] using hx.1
    rw [inter_eq_left.mpr hsub]
  rw [he, ← lp_energy]
  have hrep := weightedL2_ae N hN q (χ : ℂ → ℝ) χ.continuous.measurable
    (cutoffHeight (e q) χ) (le_max_left _ _) (scalar_coefficient_bound N hN q (e q) χ) u
  have henergy : (∫⁻ w, ENNReal.ofReal (‖scalarCutoff N hN q (e q) χ u w‖ ^ 2)) =
      ∫⁻ w, ENNReal.ofReal (‖weightedFn N hN q (χ : ℂ → ℝ) u w‖ ^ 2) :=
    lintegral_congr_ae (hrep.fun_comp (fun z => ENNReal.ofReal (‖z‖ ^ 2)))
  rw [henergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (setLIntegral_mono' e.open_target.measurableSet ?_).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  intro w hw
  by_cases hp : e.symm w ∈ chartPatch N hN q
  · have hball : w ∈ ball (e q) χ.rIn := by
      have h := hp.2
      change e (e.symm w) ∈ ball (e q) χ.rIn at h
      rwa [e.right_inv hw] at h
    have hc : χ w = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hball)
    have hl : m ≤ w.im := hheight w
      (closedBall_subset_closedBall χ.rIn_lt_rOut.le (ball_subset_closedBall hball))
    have hwpos : 0 < w.im := hm.trans_le hl
    have hd : areaWeight w ≤ ENNReal.ofReal (1/m^2) := by
      apply ENNReal.ofReal_le_ofReal
      exact one_div_le_one_div_of_le (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hl 2)
    have ht : weightedFn N hN q (χ : ℂ → ℝ) u w = u (e.symm w) := by
      change e.target.indicator (fun z => χ z * u (e.symm z)) w = u (e.symm w)
      rw [Set.indicator_of_mem hw,hc,one_mul]
    rw [show F (e.symm w) = ENNReal.ofReal (‖u (e.symm w)‖^2) from Set.indicator_of_mem hp _, ht]
    exact mul_le_mul_right' hd _
  · rw [show F (e.symm w) = 0 from Set.indicator_of_notMem hp _, mul_zero]
    exact zero_le _

end Auxiliary.QuotientCompact20261016

namespace Auxiliary.QuotientCompact20261016
open MeasureTheory Set Metric
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalWeightedL2Transport20261016
open InitialGap.PrincipalActualCutoffTransport20261016
/-- Both the coordinate measure change and the rectangle truncation are exact here. -/
theorem scalarCutoff_rectangle_norm (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) (c : ℂ) (χ : ContDiffBump c)
    (u : Lp ℝ 2 (principalBundleMeasure N)) :
    ‖rectangleTransport (rectangleLower c χ.rOut) (rectangleUpper c χ.rOut)
        (scalarCutoff N hN q c χ u)‖ = ‖scalarCutoff N hN q c χ u‖ := by
  exact rectangleTransport_norm_eq _ _ _ (weightedFn N hN q (χ : ℂ → ℝ) u)
    (weightedL2_ae N hN q (χ : ℂ → ℝ) χ.continuous.measurable
      (cutoffHeight c χ) (le_max_left _ _) (scalar_coefficient_bound N hN q c χ) u)
    (cutoff_plane_support N hN q c χ u)
end Auxiliary.QuotientCompact20261016
