import GraphInterpolation.ConcreteCutoffGeometryV1

/-!
# Actual two-scale periodization ratio and its positive denominator

SOURCE_NOT_COMPILED. The actual finite-index reduction and actual integral
SL2 action are retained. The denominator bound is derived from genuine modular
reduction, the exported actual height bound and the explicit three-bump core.
No support-cover or positive-denominator certificate is assumed. This ratio
can cut off the normalized candidate using the WIDER seed rhoY(2*Y).
No quantitative Dirichlet estimate or uniform spectral gap is claimed.
-/

namespace GraphInterpolation.ConcreteRatioGeometryV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteBumpCoreV1
open GraphInterpolation.ConcreteCutoffGeometryV1
open scoped MatrixGroups Manifold ContDiff

noncomputable section

/-- The actual ratio, with field division by zero defined by the ordinary convention. -/
def ratioY (Y : ℝ) (z : ℍ) : ℝ := pY Y z / pY (2 * Y) z

/-- Actual integral invariance transports the entire closed support, not just nonzero points. -/
theorem pY_tsupport_smul (Y : ℝ) (g : IntegralGroup) (z : ℍ)
    (hz : z ∈ tsupport (pY Y)) : g • z ∈ tsupport (pY Y) := by
  have hs : (fun w : ℍ => g • w) '' Function.support (pY Y) ⊆
      Function.support (pY Y) := by
    rintro _ ⟨w, hw, rfl⟩
    change pY Y (g • w) ≠ 0
    rw [pY_invariant]
    exact hw
  exact closure_mono hs
    (mem_closure_image ((smooth_integral_action g).continuous.continuousAt) hz)

/-- The wider seed has an actual identity summand equal to one after genuine modular reduction. -/
theorem one_le_p2Y_on_pY_tsupport (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (pY Y)) : 1 ≤ pY (2 * Y) z := by
  obtain ⟨g, hfd⟩ := ModularGroup.exists_smul_mem_fd z
  have hgs : g • z ∈ tsupport (pY Y) := pY_tsupport_smul Y g z hz
  have hheight := pY_tsupport_height_le Y hY (g • z) hgs
  have h2Y : 4 ≤ 2 * Y := by linarith
  have hone : rhoY (2 * Y) (g • z) = 1 :=
    rhoY_eq_one_on_truncated_fd (2 * Y) h2Y (g • z) hfd (by linarith)
  have hbound := rhoY_le_pY (2 * Y) h2Y (g • z)
  rw [hone, pY_invariant] at hbound
  exact hbound

/-- Both actual periodizations are nonnegative. -/
theorem ratioY_nonneg (Y : ℝ) (z : ℍ) : 0 ≤ ratioY Y z :=
  div_nonneg (pY_nonneg Y z) (pY_nonneg (2 * Y) z)

/-- Division cannot create a nonzero value where the numerator vanishes. -/
theorem ratioY_support_subset_pY (Y : ℝ) :
    Function.support (ratioY Y) ⊆ Function.support (pY Y) := by
  intro z hz
  change pY Y z ≠ 0
  intro hzero
  exact hz (by simp only [ratioY, hzero, zero_div])

/-- The same containment holds after closure. -/
theorem ratioY_tsupport_subset_pY (Y : ℝ) :
    tsupport (ratioY Y) ⊆ tsupport (pY Y) :=
  closure_mono (ratioY_support_subset_pY Y)

/-- Invariance is for the actual full integral group at every point. -/
theorem ratioY_invariant (Y : ℝ) (g : IntegralGroup) (z : ℍ) :
    ratioY Y (g • z) = ratioY Y z := by
  simp only [ratioY, pY_invariant]

/-- The actual ratio is smooth also across every zero-denominator point. -/
theorem ratioY_contMDiff (Y : ℝ) (hY : 4 ≤ Y) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (ratioY Y) := by
  have h2Y : 4 ≤ 2 * Y := by linarith
  intro z
  by_cases hz : pY (2 * Y) z = 0
  · have hnot : z ∉ tsupport (pY Y) := by
      intro hs
      have hbound := one_le_p2Y_on_pY_tsupport Y hY z hs
      linarith
    have he := notMem_tsupport_iff_eventuallyEq.mp hnot
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with w hw
    simp only [ratioY, hw, Pi.zero_apply, zero_div]
  · exact ((pY_contMDiff Y hY) z).div₀ ((pY_contMDiff (2 * Y) h2Y) z) hz

/-- This is the precise proved cover needed by the WIDER normalized candidate. -/
theorem periodize_rho2Y_ne_zero_on_ratioY_tsupport (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (ratioY Y)) : periodize (rhoY (2 * Y)) z ≠ 0 := by
  have hbound := one_le_p2Y_on_pY_tsupport Y hY z (ratioY_tsupport_subset_pY Y hz)
  change pY (2 * Y) z ≠ 0
  linarith

/-- No positive-locus premise remains for this actual smooth cutoff product. -/
theorem actual_ratio_cutoffGraphLift_contMDiff (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f) := by
  have h2Y : 4 ≤ 2 * Y := by linarith
  exact smooth_cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f
    (rhoY_contMDiff (2 * Y)) (rhoY_hasCompactSupport (2 * Y) h2Y)
    (ratioY_contMDiff Y hY) (periodize_rho2Y_ne_zero_on_ratioY_tsupport Y hY)

end
end GraphInterpolation.ConcreteRatioGeometryV1
