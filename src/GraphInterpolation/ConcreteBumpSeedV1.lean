import GraphInterpolation.ConcreteRectangleV2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# An actual compact smooth seed from three real bump functions

SOURCE_NOT_COMPILED: complete proof-source preparation only. The constructors
below use Mathlib's real inner-product-space bump functions, with no seed
existence or geometric certificate assumed. No interpolation estimate or
uniform spectral gap is claimed.
-/

namespace GraphInterpolation.ConcreteBumpSeedV1

open Set UpperHalfPlane
open GraphInterpolation.ConcreteRectangleV2
open scoped Manifold ContDiff

noncomputable section

/-- The horizontal bump has inner radius one half and outer radius three quarters. -/
def bx : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The lower bump is removed to keep the seed away from the real axis. -/
def bl : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 5 / 6
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The upper bump is evaluated at the rescaled height. -/
def bu : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The actual real seed on the actual upper half plane. -/
def rhoY (Y : ℝ) (z : ℍ) : ℝ :=
  bx z.re * (1 - bl z.im) * bu (z.im / Y)

/-- The same formula on the ambient real two-dimensional complex vector space. -/
def ambientRho (Y : ℝ) (z : ℂ) : ℝ :=
  bx z.re * (1 - bl z.im) * bu (z.im / Y)

/-- Each factor lies between zero and one; no condition on the scale is needed here. -/
theorem rhoY_mem_Icc (Y : ℝ) (z : ℍ) : rhoY Y z ∈ Icc (0 : ℝ) 1 := by
  have hx0 : 0 ≤ bx z.re := bx.nonneg
  have hx1 : bx z.re ≤ 1 := bx.le_one
  have hl0 : 0 ≤ bl z.im := bl.nonneg
  have hl1 : bl z.im ≤ 1 := bl.le_one
  have hu0 : 0 ≤ bu (z.im / Y) := bu.nonneg
  have hu1 : bu (z.im / Y) ≤ 1 := bu.le_one
  have hmiddle0 : 0 ≤ 1 - bl z.im := sub_nonneg.mpr hl1
  have hmiddle1 : 1 - bl z.im ≤ 1 := by linarith
  have hleft : bx z.re * (1 - bl z.im) ≤ 1 :=
    mul_le_one₀ hx1 hmiddle0 hmiddle1
  exact ⟨mul_nonneg (mul_nonneg hx0 hmiddle0) hu0, mul_le_one₀ hleft hu0 hu1⟩

/-- The fixed lower patch is reproduced by the actual seed for every scale at least four. -/
theorem rhoY_eq_one_on_lowerRectangle (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ lowerRectangle) : rhoY Y z = 1 := by
  change abs z.re < (1 / 8 : ℝ) ∧ 2 < z.im ∧ z.im < 3 at hz
  have hYpos : 0 < Y := by linarith
  have hx : bx z.re = 1 := by
    apply bx.one_of_mem_closedBall
    change dist z.re 0 ≤ (1 / 2 : ℝ)
    rw [Real.dist_eq, sub_zero]
    linarith [hz.1]
  have hl : bl z.im = 0 := by
    apply bl.zero_of_le_dist
    change (5 / 6 : ℝ) ≤ dist z.im 0
    rw [Real.dist_eq, sub_zero, abs_of_pos z.im_pos]
    linarith [hz.2.1]
  have hu : bu (z.im / Y) = 1 := by
    apply bu.one_of_mem_closedBall
    change dist (z.im / Y) 0 ≤ (2 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg z.im_pos.le hYpos.le)]
    apply (div_le_iff₀ hYpos).mpr
    linarith [hz.2.2]
  simp only [rhoY, hx, hl, hu, sub_zero, one_mul]

/-- Nonzero seed values satisfy actual horizontal, lower-height, and upper-height bounds. -/
theorem rhoY_support_bounds (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ Function.support (rhoY Y)) :
    abs z.re < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < z.im ∧ z.im < 3 * Y := by
  change bx z.re * (1 - bl z.im) * bu (z.im / Y) ≠ 0 at hz
  have hp := mul_ne_zero_iff.mp hz
  have hleft := mul_ne_zero_iff.mp hp.1
  have hx : z.re ∈ Function.support bx := hleft.1
  rw [bx.support_eq] at hx
  change dist z.re 0 < (3 / 4 : ℝ) at hx
  rw [Real.dist_eq, sub_zero] at hx
  have hl : (3 / 4 : ℝ) < z.im := by
    by_contra hn
    have hy : z.im ≤ (3 / 4 : ℝ) := le_of_not_gt hn
    have hbl : bl z.im = 1 := by
      apply bl.one_of_mem_closedBall
      change dist z.im 0 ≤ (3 / 4 : ℝ)
      simpa only [Real.dist_eq, sub_zero, abs_of_pos z.im_pos] using hy
    exact hleft.2 (by rw [hbl]; norm_num)
  have hYpos : 0 < Y := by linarith
  have hu : z.im / Y ∈ Function.support bu := hp.2
  rw [bu.support_eq] at hu
  change dist (z.im / Y) 0 < (3 : ℝ) at hu
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos z.im_pos hYpos)] at hu
  exact ⟨hx, hl, (div_lt_iff₀ hYpos).mp hu⟩

/-- The support condition used in the normalized reproduction lemma is now derived. -/
theorem rhoY_support_subset_seedStrip (Y : ℝ) (hY : 4 ≤ Y) :
    Function.support (rhoY Y) ⊆ seedStrip := by
  intro z hz
  have h := rhoY_support_bounds Y hY z hz
  exact ⟨h.1.le, h.2.1.le⟩

/-- A closed box with strictly positive lower height is compact in the actual upper half plane. -/
def supportBox (Y : ℝ) : Set ℍ :=
  {z | abs z.re ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 3 * Y}

theorem isCompact_supportBox (Y : ℝ) : IsCompact (supportBox Y) := by
  have himage : ((↑) : ℍ → ℂ) '' supportBox Y =
      Complex.reProdIm (Icc (-(3 / 4 : ℝ)) (3 / 4)) (Icc (3 / 4 : ℝ) (3 * Y)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change abs z.re ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ z.im ∧ z.im ≤ 3 * Y at hz
      change z.re ∈ Icc (-(3 / 4 : ℝ)) (3 / 4) ∧ z.im ∈ Icc (3 / 4 : ℝ) (3 * Y)
      exact ⟨abs_le.mp hz.1, hz.2⟩
    · intro hw
      change w.re ∈ Icc (-(3 / 4 : ℝ)) (3 / 4) ∧ w.im ∈ Icc (3 / 4 : ℝ) (3 * Y) at hw
      refine ⟨⟨w, by linarith [hw.2.1]⟩, ?_, rfl⟩
      change abs w.re ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ w.im ∧ w.im ≤ 3 * Y
      exact ⟨abs_le.mpr hw.1, hw.2⟩
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  rw [himage]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- Compact support follows from the joint box bounds, not from either coordinate factor alone. -/
theorem rhoY_hasCompactSupport (Y : ℝ) (hY : 4 ≤ Y) : HasCompactSupport (rhoY Y) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_supportBox Y)
  intro z hz
  have h := rhoY_support_bounds Y hY z hz
  exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- The ambient formula is smooth as a real function on the complex plane. -/
theorem ambientRho_contDiff (Y : ℝ) : ContDiff ℝ ∞ (ambientRho Y) := by
  have hx : ContDiff ℝ ∞ (fun z : ℂ => bx z.re) :=
    bx.contDiff.comp Complex.reCLM.contDiff
  have hl : ContDiff ℝ ∞ (fun z : ℂ => bl z.im) :=
    bl.contDiff.comp Complex.imCLM.contDiff
  have hu : ContDiff ℝ ∞ (fun z : ℂ => bu (z.im / Y)) :=
    bu.contDiff.comp (Complex.imCLM.contDiff.div_const Y)
  exact (hx.mul (contDiff_const.sub hl)).mul hu

/-- This is the exact real manifold-smoothness required by actual smooth periodization. -/
theorem rhoY_contMDiff (Y : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (rhoY Y) := by
  have hcoeC : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((↑) : ℍ → ℂ) :=
    UpperHalfPlane.contMDiff_coe
  have hcoeR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) := by
    intro z
    have hh := _root_.contMDiffAt_iff.mp (hcoeC z)
    apply _root_.contMDiffAt_iff.mpr
    exact ⟨hh.1, hh.2.restrict_scalars ℝ⟩
  change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (ambientRho Y ∘ ((↑) : ℍ → ℂ))
  exact (ambientRho_contDiff Y).comp_contMDiff hcoeR

end
end GraphInterpolation.ConcreteBumpSeedV1
