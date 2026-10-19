import InitialGap.PrincipalRayleighInfimum

/-! First variation of a TRUE actual constrained Rayleigh minimizer. This leaf
uses neither a spectral basis nor a global cusp compact-resolvent assertion.
Source draft; native acceptance remains separate. -/
noncomputable section
open Set Filter Topology
set_option maxHeartbeats 2000000
namespace Auxiliary.RayleighFirstVariation20261016

/-- A globally nonnegative scalar quadratic with zero constant term has zero linear term. -/
theorem linear_term_eq_zero_of_quadratic_nonneg (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t) : b = 0 := by
  by_contra hb
  have hd : 0 < a + 1 := by linarith
  have hd0 : a + 1 ≠ 0 := ne_of_gt hd
  have hid : a * (-b / (a + 1)) ^ 2 + 2 * b * (-b / (a + 1)) =
      -(b ^ 2 * (a + 2) / (a + 1) ^ 2) := by
    field_simp [hd0]; ring
  have hnonneg := h (-b / (a + 1))
  rw [hid] at hnonneg
  have hpos : 0 < b ^ 2 * (a + 2) / (a + 1) ^ 2 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hb) (by linarith)) (sq_pos_of_pos hd)
  linarith

variable {H E : Type*}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem map_normSq_add_smul (A : H →L[ℝ] E) (x v : H) (t : ℝ) :
    ‖A (x + t • v)‖ ^ 2 = ‖A x‖ ^ 2 +
      2 * t * inner ℝ (A x) (A v) + t ^ 2 * ‖A v‖ ^ 2 := by
  rw [map_add, map_smul, norm_add_sq_real, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end Auxiliary.RayleighFirstVariation20261016

namespace InitialGap.PrincipalRayleighEulerLagrange20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalRayleighInfimum20261016 Auxiliary.RayleighFirstVariation20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- True constrained minimizers satisfy the actual weak energy eigen-equation.
The unit/minimum properties here are properties of the input minimizer, and the
separate existence theorem constructs it; no weak-equation certificate is assumed. -/
theorem actual_minimizer_euler_lagrange
    (T : HilbertDomain N →L[ℝ] K) (x : HilbertDomain N)
    (hx : x ∈ unitConstraintSet N T)
    (hmin : ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N T)
    (v : HilbertDomain N) (hv : T v = 0) :
    inner ℝ (gradientProjection N x) (gradientProjection N v) =
      rayleighInfimum N T * inner ℝ (scalarInclusion N x) (scalarInclusion N v) := by
  let a := ‖gradientProjection N v‖ ^ 2 -
    rayleighInfimum N T * ‖scalarInclusion N v‖ ^ 2
  let b := inner ℝ (gradientProjection N x) (gradientProjection N v) -
    rayleighInfimum N T * inner ℝ (scalarInclusion N x) (scalarInclusion N v)
  have ha : 0 ≤ a := sub_nonneg.mpr (rayleighInfimum_mul_mass_le N T v hv)
  have hquadratic : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t := by
    intro t
    have hconstraint : T (x + t • v) = 0 := by
      rw [map_add, map_smul, hx.1, hv, smul_zero, add_zero]
    have h := sub_nonneg.mpr (rayleighInfimum_mul_mass_le N T (x + t • v) hconstraint)
    rw [map_normSq_add_smul (gradientProjection N) x v t,
      map_normSq_add_smul (scalarInclusion N) x v t] at h
    dsimp only [a, b]
    nlinarith only [h, hx.2, hmin]
  have hb := linear_term_eq_zero_of_quadratic_nonneg a b ha hquadratic
  exact sub_eq_zero.mp hb

end InitialGap.PrincipalRayleighEulerLagrange20261016
