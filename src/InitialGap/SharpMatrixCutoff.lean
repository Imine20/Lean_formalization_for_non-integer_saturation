import InitialGap.OrbitCount

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.SharpKernelCount20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016
noncomputable section
open Classical

lemma integral_entry_sq_le_sum (g : IntegralGroup) (i j : Fin 2) :
    (g i j : ℝ)^2 ≤ (g 0 0 : ℝ)^2+(g 0 1 : ℝ)^2+(g 1 0 : ℝ)^2+(g 1 1 : ℝ)^2 := by
  fin_cases i <;> fin_cases j <;> dsimp at * <;>
    nlinarith [sq_nonneg (g 0 0 : ℝ),sq_nonneg (g 0 1 : ℝ),
      sq_nonneg (g 1 0 : ℝ),sq_nonneg (g 1 1 : ℝ)]

/-- Two actual cutoff supports force a quadratic cosh bound at their centres. -/
theorem support_cosh_bound {R : ℝ} (hR : 0 ≤ R) (z w x : ℍ)
    (hz : pointPair z x ≤ R) (hw : pointPair w x ≤ R) :
    Real.cosh (dist z w) ≤ 2*(1+2*R)^2 := by
  have hz' : Real.cosh (dist z x) ≤ 1+2*R := by rw [pointPair_eq] at hz; linarith
  have hw' : Real.cosh (dist x w) ≤ 1+2*R := by
    rw [pointPair_eq, dist_comm w x] at hw; linarith
  have ht : Real.cosh (dist z w) ≤ Real.cosh (dist z x + dist x w) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg,
      abs_of_nonneg (by positivity : 0 ≤ dist z x + dist x w)]; exact dist_triangle _ _ _)
  have hs : Real.sinh (dist z x)*Real.sinh (dist x w) ≤
      Real.cosh (dist z x)*Real.cosh (dist x w) :=
    mul_le_mul (Real.sinh_lt_cosh _).le (Real.sinh_lt_cosh _).le
      (Real.sinh_nonneg_iff.mpr dist_nonneg) (Real.cosh_pos _).le
  have hm := mul_le_mul hz' hw' (Real.cosh_pos _).le (by positivity : 0 ≤ 1+2*R)
  rw [Real.cosh_add] at ht
  nlinarith

/-- Sharp linear entry cutoff for DISTINCT integral matrices whose seed supports meet. -/
theorem support_entry_bound {R : ℝ} (hR : 0 ≤ R) (g : IntegralGroup) (x : ℍ)
    (h1 : pointPair I x ≤ R) (h2 : pointPair (g • I) x ≤ R) (i j : Fin 2) :
    |(g i j : ℝ)| ≤ 4*R+2 := by
  have hc := support_cosh_bound hR I (g • I) x h1 h2
  rw [cosh_integral_I] at hc
  have hs : (g i j : ℝ)^2 ≤ (4*R+2)^2 := by
    nlinarith [integral_entry_sq_le_sum g i j]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa using hs)

/-- Outside the sharp box the actual seed product vanishes identically. -/
theorem seed_product_zero_of_entry_large {R : ℝ} (hR : 0 ≤ R) (g : IntegralGroup)
    (i j : Fin 2) (hg : 4*R+2 < |(g i j : ℝ)|) (x : ℍ) :
    cutoffSeed R I x * cutoffSeed R (g • I) x = 0 := by
  by_cases h1 : pointPair I x ≤ R
  · have h2 : ¬ pointPair (g • I) x ≤ R := by
      intro h2
      exact (not_lt_of_ge (support_entry_bound hR g x h1 h2 i j)) hg
    simp only [cutoffSeed, radialSeed, if_neg h2, mul_zero]
  · simp only [cutoffSeed, radialSeed, if_neg h1, zero_mul]

/-- The reciprocal weight is controlled by the actual point-pair parameter. -/
theorem entry_le_two_sqrt_pointPair (g : IntegralGroup) (i j : Fin 2) :
    |(g i j : ℝ)| ≤ 2*Real.sqrt (pointPair I (g • I)+1) := by
  have he : 4*(pointPair I (g • I)+1) =
      (g 0 0 : ℝ)^2+(g 0 1 : ℝ)^2+(g 1 0 : ℝ)^2+(g 1 1 : ℝ)^2+2 := by
    rw [pointPair_eq, cosh_integral_I]
    ring
  have hp : 0 ≤ pointPair I (g • I)+1 := by linarith [pointPair_nonneg I (g • I)]
  have hsqrt := Real.sq_sqrt hp
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith [integral_entry_sq_le_sum g i j]
end
end InitialGap.SharpKernelCount20261016
