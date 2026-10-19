import InitialGap.PrincipalRayleighMinimizer
import InitialGap.PrincipalRayleighEulerLagrange
import Auxiliary.QuotientCompact20261016.ActualCompactHead

/-! SOURCE-ONLY integration draft. The genuine quotient compact-head proof must
be independently accepted and joined before compiling this leaf. This file is
not part of the frozen first-three native unit or the planned joint-seven gate. -/
noncomputable section
namespace InitialGap.PrincipalActualRayleighMinimizer20261016
open PrincipalGradientHilbertForm20261016 PrincipalRayleighInfimum20261016
open PrincipalRayleighMinimizer20261016 PrincipalRayleighEulerLagrange20261016
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The original quotient's derived compact-head map discharges the earlier
explicit compactness premise. The constraint is nonempty and its ACTUAL energy
infimum lies below the proved nonescape threshold. -/
theorem exists_actual_minimizer
    (T : HilbertDomain N →L[ℝ] K)
    (hne : (unitConstraintSet N T).Nonempty)
    (hlam : rayleighInfimum N T < 1 / 8) :
    ∃ x : HilbertDomain N, x ∈ unitConstraintSet N T ∧
      ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N T := by
  exact exists_actual_low_rayleigh_minimizer N T 1 (le_refl 1) hne
    (Auxiliary.QuotientCompact20261016.actual_original_compact_head N 1) hlam

/-- An actual attained constrained infimum also satisfies the genuine energy
first variation on that constraint kernel. No desired minimizer or eigen-equation
is supplied as a premise. -/
theorem exists_actual_minimizer_euler_lagrange
    (T : HilbertDomain N →L[ℝ] K)
    (hne : (unitConstraintSet N T).Nonempty)
    (hlam : rayleighInfimum N T < 1 / 8) :
    ∃ x : HilbertDomain N, x ∈ unitConstraintSet N T ∧
      ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N T ∧
      ∀ v : HilbertDomain N, T v = 0 →
        inner ℝ (gradientProjection N x) (gradientProjection N v) =
          rayleighInfimum N T * inner ℝ (scalarInclusion N x) (scalarInclusion N v) := by
  obtain ⟨x, hx, he⟩ := exists_actual_minimizer N T hne hlam
  exact ⟨x, hx, he, fun v hv => actual_minimizer_euler_lagrange N T x hx he v hv⟩

end InitialGap.PrincipalActualRayleighMinimizer20261016
