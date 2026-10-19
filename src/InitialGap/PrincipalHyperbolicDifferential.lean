import InitialGap.PrincipalSmoothAtlas
import InitialGap.ActionCoordinates
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Actual hyperbolic differential of the derived principal atlas.
The coordinate functions, group action, quotient and atlas are the supplied originals. -/
noncomputable section
open UpperHalfPlane
namespace InitialGap.PrincipalHyperbolicDifferential20261016
open AnalyticDensity20261016 PrincipalSmoothAtlas20261016
open PrincipalLocalHomeomorphism20261016

/-- Complex multiplier of the actual derivative, with determinant one. -/
def mobiusMultiplier (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  1 / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2

theorem mobius_hasDerivAt (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (complexMobius g) (mobiusMultiplier g z) z := by
  exact mobius_hasDeriv g ⟨z,hz⟩

/-- The actual real differential, not an assumed tangent transformation. -/
def mobiusDifferential (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight (mobiusMultiplier g z)).restrictScalars ℝ

theorem mobius_hasFDerivAt_real (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (z : ℂ) (hz : 0 < z.im) :
    HasFDerivAt (complexMobius g) (mobiusDifferential g z) z :=
  (mobius_hasDerivAt g z hz).hasFDerivAt.restrictScalars ℝ

/-- Squared hyperbolic tangent length in the genuine upper half-plane metric. -/
def tangentNormSq (z : ℍ) (v : ℂ) : ℝ := Complex.normSq v / z.im ^ 2

lemma multiplier_normSq (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    Complex.normSq (mobiusMultiplier g z) =
      1 / (denominatorSq (g 1 0) (g 1 1) z.re z.im) ^ 2 := by
  rw [mobiusMultiplier, map_div₀, map_one, map_pow]
  congr 2
  simp [Complex.normSq_apply, denominatorSq, pow_two]

theorem actual_tangent_isometry (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (z : ℍ) (v : ℂ) :
    tangentNormSq (g • z) (mobiusDifferential g z v) = tangentNormSq z v := by
  change Complex.normSq (v * mobiusMultiplier g z) / (g • z).im ^ 2 = _
  rw [Complex.normSq_mul, multiplier_normSq, actual_im]
  change Complex.normSq v * (1 / denominatorSq (g 1 0) (g 1 1) z.re z.im ^ 2) /
    (z.im / denominatorSq (g 1 0) (g 1 1) z.re z.im) ^ 2 = Complex.normSq v / z.im ^ 2
  rw [div_pow]
  have h := (actual_denominator_pos g z).ne'
  have hy := z.im_pos.ne'
  field_simp

end InitialGap.PrincipalHyperbolicDifferential20261016

namespace InitialGap.PrincipalHyperbolicDifferential20261016
open AnalyticDensity20261016 PrincipalSmoothAtlas20261016
open PrincipalComplexAtlas20261016 Topology Filter

/-- Every derived chart transition has the actual real Möbius differential. -/
theorem chart_transition_hasFDerivAt (N : ℕ) (hN : 3 ≤ N)
    (q r : PrincipalSurface N) (z : ℂ)
    (hz : z ∈ ((complexChart N hN q).symm.trans (complexChart N hN r)).source) :
    ∃ g : CongruenceSubgroup.Gamma N,
      HasFDerivAt
        (((complexChart N hN q).symm.trans (complexChart N hN r)) : ℂ → ℂ)
        (mobiusDifferential g.val z) z := by
  obtain ⟨g,V,hV,hzV,he⟩ := complexChart_transition_locally_mobius N hN q r z hz
  refine ⟨g,?_⟩
  apply (mobius_hasFDerivAt_real g.val z
    (complexChart_target_im_pos N hN q z hz.1)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzV] with w hw
  exact he hw

/-- Euclidean representation of covector pullback by the actual differential. -/
def covectorPullback (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z w : ℂ) : ℂ :=
  star (mobiusMultiplier g z) * w

/-- The cometric is y² times the Euclidean squared gradient length. -/
def cotangentNormSq (z : ℍ) (w : ℂ) : ℝ := z.im ^ 2 * Complex.normSq w

/-- Exact invariant hyperbolic energy density for actual covector pullback. -/
theorem actual_cotangent_isometry (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (z : ℍ) (w : ℂ) :
    cotangentNormSq z (covectorPullback g z w) = cotangentNormSq (g • z) w := by
  unfold cotangentNormSq covectorPullback
  rw [Complex.normSq_mul]
  simp only [Complex.star_def, Complex.normSq_conj]
  rw [multiplier_normSq, actual_im]
  change z.im ^ 2 * (1 / denominatorSq (g 1 0) (g 1 1) z.re z.im ^ 2 * Complex.normSq w) =
    (z.im / denominatorSq (g 1 0) (g 1 1) z.re z.im) ^ 2 * Complex.normSq w
  rw [div_pow]
  ring

/-- Weighting the cometric energy by the genuine hyperbolic area density
recovers the Euclidean Dirichlet integrand exactly. -/
theorem energy_area_cancellation (z : ℍ) (w : ℂ) :
    cotangentNormSq z w * (1 / z.im ^ 2) = Complex.normSq w := by
  dsimp [cotangentNormSq]
  have hy := z.im_pos.ne'
  field_simp

end InitialGap.PrincipalHyperbolicDifferential20261016

namespace InitialGap.PrincipalHyperbolicDifferential20261016

/-- Coordinates of the Euclidean gradient of a real covector. -/
def gradientCoordinates (L : ℂ →L[ℝ] ℝ) : ℂ := (L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I

lemma real_covector_apply (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L Complex.I := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rfl

/-- The coordinate gradient transformation is proved from the real differential. -/
theorem gradientCoordinates_comp (L : ℂ →L[ℝ] ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) :
    gradientCoordinates (L.comp (mobiusDifferential g z)) =
      covectorPullback g z (gradientCoordinates L) := by
  change (L ((1 : ℂ) * mobiusMultiplier g z) : ℂ) +
      (L (Complex.I * mobiusMultiplier g z) : ℂ) * Complex.I =
    star (mobiusMultiplier g z) * ((L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I)
  rw [real_covector_apply L ((1 : ℂ) * mobiusMultiplier g z),
    real_covector_apply L (Complex.I * mobiusMultiplier g z)]
  apply Complex.ext <;>
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

/-- Genuine cometric covariance, now for the differential of a scalar function. -/
theorem scalar_energy_covariance (L : ℂ →L[ℝ] ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    cotangentNormSq z (gradientCoordinates (L.comp (mobiusDifferential g z))) =
      cotangentNormSq (g • z) (gradientCoordinates L) := by
  rw [gradientCoordinates_comp]
  exact actual_cotangent_isometry g z _

end InitialGap.PrincipalHyperbolicDifferential20261016

namespace InitialGap.PrincipalHyperbolicDifferential20261016

/-- The actual y²-weighted Euclidean gradient, in an upper-half-plane lift. -/
def hyperbolicGradient (z : ℍ) (L : ℂ →L[ℝ] ℝ) : ℂ :=
  ((z.im ^ 2 : ℝ) : ℂ) * gradientCoordinates L

/-- Vector covariance of the hyperbolic gradient under the actual differential. -/
theorem hyperbolicGradient_covariance (L : ℂ →L[ℝ] ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    mobiusDifferential g z
      (hyperbolicGradient z (L.comp (mobiusDifferential g z))) =
      hyperbolicGradient (g • z) L := by
  have hs : z.im ^ 2 * Complex.normSq (mobiusMultiplier g z) = (g • z).im ^ 2 := by
    rw [multiplier_normSq, actual_im]
    change z.im ^ 2 * (1 / denominatorSq (g 1 0) (g 1 1) z.re z.im ^ 2) =
      (z.im / denominatorSq (g 1 0) (g 1 1) z.re z.im) ^ 2
    rw [div_pow]
    ring
  unfold hyperbolicGradient
  rw [gradientCoordinates_comp]
  change (((z.im ^ 2 : ℝ) : ℂ) * (star (mobiusMultiplier g z) * gradientCoordinates L)) *
    mobiusMultiplier g z = _
  calc
    _ = ((z.im ^ 2 : ℝ) : ℂ) * (mobiusMultiplier g z * star (mobiusMultiplier g z)) *
        gradientCoordinates L := by ring
    _ = _ := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, hs]

/-- The constructed vector has exactly the cometric energy as squared length. -/
theorem hyperbolicGradient_normSq (z : ℍ) (L : ℂ →L[ℝ] ℝ) :
    tangentNormSq z (hyperbolicGradient z L) =
      cotangentNormSq z (gradientCoordinates L) := by
  dsimp [tangentNormSq, hyperbolicGradient, cotangentNormSq]
  rw [Complex.normSq_mul]
  simp only [Complex.normSq_ofReal]
  have hy := z.im_pos.ne'
  field_simp

end InitialGap.PrincipalHyperbolicDifferential20261016
