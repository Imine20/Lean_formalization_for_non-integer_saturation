import InitialGap.SeedArea
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016

/-- A flat smooth radial cutoff at point-pair radius R. -/
def smoothSeed (R : ℝ) (z w : ℍ) : ℝ :=
  Real.smoothTransition (1 - pointPair z w / R)

lemma smoothSeed_nonneg (R : ℝ) (z w : ℍ) : 0 ≤ smoothSeed R z w :=
  Real.smoothTransition.nonneg _

lemma smoothSeed_le_one (R : ℝ) (z w : ℍ) : smoothSeed R z w ≤ 1 :=
  Real.smoothTransition.le_one _

lemma smoothSeed_self (R : ℝ) (z : ℍ) : smoothSeed R z z = 1 := by
  simp [smoothSeed, pointPair, Real.smoothTransition.one]

lemma smoothSeed_zero {R : ℝ} (hR : 0 < R) (z w : ℍ)
    (h : R ≤ pointPair z w) : smoothSeed R z w = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hd : 1 ≤ pointPair z w / R := (le_div_iff₀ hR).2 (by simpa using h)
  linarith

lemma smoothSeed_pos {R : ℝ} (hR : 0 < R) (z w : ℍ)
    (h : pointPair z w < R) : 0 < smoothSeed R z w := by
  apply Real.smoothTransition.pos_of_pos
  have hd : pointPair z w / R < 1 := (div_lt_one hR).2 h
  linarith

lemma smoothSeed_symm (R : ℝ) (z w : ℍ) : smoothSeed R z w = smoothSeed R w z := by
  simp only [smoothSeed, pointPair_symm]

lemma smoothSeed_invariant (R : ℝ) (g : IntegralGroup) (z w : ℍ) :
    smoothSeed R (g • z) (g • w) = smoothSeed R z w := by
  simp only [smoothSeed, pointPair_invariant]

lemma smoothSeed_continuous (R : ℝ) (z : ℍ) : Continuous (smoothSeed R z) := by
  have hc : Continuous (pointPair z) := by
    have he : pointPair z = fun w => (Real.cosh (dist z w) - 1) / 2 := funext (pointPair_eq z)
    rw [he]
    fun_prop
  exact Real.smoothTransition.continuous.comp (continuous_const.sub (hc.div_const R))

/-- The seed is dominated by the actual finite-area sharp radial cutoff. -/
lemma smoothSeed_le_cutoff {R : ℝ} (hR : 0 < R) (z w : ℍ) :
    smoothSeed R z w ≤ (cutoffSeed R z w).toReal := by
  by_cases h : pointPair z w ≤ R
  · simpa [cutoffSeed, radialSeed, h] using smoothSeed_le_one R z w
  · rw [smoothSeed_zero hR z w (le_of_lt (lt_of_not_ge h))]
    exact ENNReal.toReal_nonneg

lemma smoothSeed_integrable {R : ℝ} (hR : 0 < R) (z : ℍ) :
    Integrable (smoothSeed R z) halfPlaneArea := by
  have hi : Integrable (fun w => (cutoffSeed R z w).toReal) halfPlaneArea :=
    integrable_toReal_of_lintegral_ne_top (cutoffSeed_measurable R z).aemeasurable
      (cutoff_seed_integral_ne_top hR.le z)
  apply hi.mono' (smoothSeed_continuous R z).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothSeed_nonneg R z w)]
    exact smoothSeed_le_cutoff hR z w)

/-- Ambient coordinates avoid the nonsmooth distance at the diagonal. -/
def ambientSeed (R : ℝ) (z : ℍ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (1 - ((z.re-p.1)^2 + (z.im-p.2)^2) / (4*z.im*p.2) / R)

lemma ambientSeed_actual (R : ℝ) (z w : ℍ) :
    ambientSeed R z (w.re,w.im) = smoothSeed R z w := by
  simp only [ambientSeed, smoothSeed, pointPair, complex_dist_sq]

lemma ambientSeed_smooth (R : ℝ) (z : ℍ) :
    ContDiffOn ℝ ∞ (ambientSeed R z) {p : ℝ × ℝ | 0 < p.2} := by
  apply Real.smoothTransition.contDiff.comp_contDiffOn
  apply contDiffOn_const.sub
  apply ContDiffOn.div_const
  apply ContDiffOn.div
  · fun_prop
  · fun_prop
  · intro p hp
    have hp' : 0 < p.2 := hp
    positivity

/-- This is a genuine actual-quotient kernel, still in the nonnegative extended range.
Finiteness, operator bounds and smoothing of arbitrary L2 inputs are further obligations. -/
def smoothQuotientKernel (N : ℕ) (R : ℝ) :
    PrincipalSurface N → PrincipalSurface N → ℝ≥0∞ :=
  automorphicKernel N (fun z w => ENNReal.ofReal (smoothSeed R z w))
    (fun g z w => congrArg ENNReal.ofReal (smoothSeed_invariant R g z w))

lemma smoothQuotientKernel_unfold (N : ℕ) [NeZero N] (R : ℝ) (z : ℍ) :
    (∫⁻ q, smoothQuotientKernel N R (principalProjection N z) q ∂principalBundleMeasure N) =
      ∫⁻ w, ENNReal.ofReal (smoothSeed R z w) ∂halfPlaneArea := by
  apply automorphicKernel_unfold
  intro w
  exact (smoothSeed_continuous R w).measurable.ennreal_ofReal

end Auxiliary.WeakSpectralSmoothing20261016
