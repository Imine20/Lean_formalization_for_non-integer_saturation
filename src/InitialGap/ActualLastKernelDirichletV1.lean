import InitialGap.PrincipalPrimitiveExclusionBundleV5
import InitialGap.PrincipalCongruenceWeakEigen
import Auxiliary.WeakSpectralSmoothing20261016.OperatorDeckV4

noncomputable section
set_option maxHeartbeats 2000000
namespace InitialGap.Continuation005
open AnalyticDensity20261016 PrincipalClosedGradient20261016
open PrincipalGradientHilbertForm20261016 PrincipalDeckHilbert20261016
open PrincipalSubgroupWeakEigen20261016 PrincipalCongruenceWeakEigen20261016
open PrincipalRayleighInfimum20261016 PrincipalHighBranch20261016
open Auxiliary.LowEigenspace20261016 Auxiliary.WeakSpectralSmoothing20261016
local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- Scalar inclusion intertwines the original quotient action, including its chosen representatives. -/
theorem scalarInclusion_quotientDeck (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) (x : HilbertDomain N) :
    scalarInclusion N (quotientHilbertDeckRepresentation N g x) =
      PrincipalDeckLp20261016.deckLpAction N ℝ ℝ g.out (scalarInclusion N x) := by
  have hg : (QuotientGroup.mk g.out : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) = g :=
    Quotient.out_eq g
  calc
    _ = scalarInclusion N (quotientHilbertDeckRepresentation N (QuotientGroup.mk g.out) x) := by rw [hg]
    _ = _ := scalarInclusion_hilbertDeck N _ x

/-- Both averages use exactly the same actual subgroup and normalized finite sum. -/
theorem scalarInclusion_subgroupAverage (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)) [Fintype S]
    (x : HilbertDomain N) :
    scalarInclusion N (subgroupAverage N S x) =
      congruenceSubgroupAverage N S (scalarInclusion N x) := by
  classical
  rw [subgroupAverage, Auxiliary.FiniteHilbertAverage20261016.average_apply]
  simp only [map_smul, map_sum, congruenceSubgroupAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact scalarInclusion_quotientDeck N g.val x

theorem scalarInclusion_congruenceAverage (N M : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) :
    scalarInclusion N (congruenceAverage N M x) =
      congruenceSubgroupAverage N (congruenceImage N M) (scalarInclusion N x) :=
  scalarInclusion_subgroupAverage N _ x

theorem congruenceAverage_zero_iff (N M : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) :
    congruenceAverage N M x = 0 ↔
      congruenceSubgroupAverage N (congruenceImage N M) (scalarInclusion N x) = 0 := by
  rw [← scalarInclusion_congruenceAverage]
  constructor
  · intro h; simp [h]
  · intro h
    exact scalarInclusion_injective N (by simpa using h)

/-- Exclusion of genuine moving weak minimizers forces the actual constrained infimum. -/
theorem rayleigh_lower_of_lastKernelFixed (n : ℕ) (hn : 2 ≤ n)
    (hfix : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1/16 → actualLastKernelFixed n hn lam) :
    letI : Fact (3 ≤ 3^n) := ⟨by
      have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this⟩
    (unitConstraintSet (3^n) (congruenceAverage (3^n) (3^(n-1)))).Nonempty →
      (1/16:ℝ) ≤ rayleighInfimum (3^n) (congruenceAverage (3^n) (3^(n-1))) := by
  letI : Fact (3 ≤ 3^n) := ⟨by
    have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this⟩
  intro hne
  by_contra hlow
  have hl : rayleighInfimum (3^n) (congruenceAverage (3^n) (3^(n-1))) < 1/16 := lt_of_not_ge hlow
  obtain ⟨x, hx, he, hw, A, hA, hm⟩ := exists_actual_congruence_weak_minimizer
    (3^n) (3^(n-1)) hne (by linarith)
  have hnonneg : 0 ≤ rayleighInfimum (3^n) (congruenceAverage (3^n) (3^(n-1))) := by
    rw [← he]
    exact sq_nonneg _
  let u : weakEigenspace (3^n) (rayleighInfimum (3^n) (congruenceAverage (3^n) (3^(n-1)))) :=
    ⟨x, hw⟩
  exact hm (hfix _ hnonneg (le_of_lt hl) u A hA)

/-- The original actual last-congruence-average kernel has a uniform high-level Dirichlet bound. -/
theorem exists_uniform_actual_last_kernel_dirichlet :
    ∃ (n0 : ℕ) (h0 : 2 ≤ n0), ∀ (n : ℕ) (hn : n0 ≤ n),
      letI : Fact (3 ≤ 3^n) := ⟨by
        have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this⟩
      ∀ x : HilbertDomain (3^n), congruenceAverage (3^n) (3^(n-1)) x = 0 →
        (1/16:ℝ)*‖scalarInclusion (3^n) x‖^2 ≤ ‖gradientProjection (3^n) x‖^2 := by
  obtain ⟨n0, h0, hex⟩ := exists_uniform_high_conductor_low_eigenvalue_exclusion
  refine ⟨n0, h0, ?_⟩
  intro n hn
  letI : Fact (3 ≤ 3^n) := ⟨by
    have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this⟩
  intro x hx
  by_cases hz : scalarInclusion (3^n) x = 0
  · have hx0 : x = 0 := scalarInclusion_injective (3^n) (by simpa using hz)
    simp [hx0]
  have hr : ‖scalarInclusion (3^n) x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let r : ℝ := ‖scalarInclusion (3^n) x‖
  have hne : (unitConstraintSet (3^n) (congruenceAverage (3^n) (3^(n-1)))).Nonempty := by
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · rw [map_smul, hx, smul_zero]
    · rw [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      change (r⁻¹ * r)^2 = 1
      rw [inv_mul_cancel₀ hr, one_pow]
  have hl := rayleigh_lower_of_lastKernelFixed n (h0.trans hn) (hex n hn) hne
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans
    (rayleighInfimum_mul_mass_le (3^n) _ x hx)

/-- The same bound with the original ScalarL2 finite-average-zero hypothesis. -/
theorem exists_uniform_actual_scalar_last_kernel_dirichlet :
    ∃ (n0 : ℕ) (h0 : 2 ≤ n0), ∀ (n : ℕ) (hn : n0 ≤ n),
      letI : Fact (3 ≤ 3^n) := ⟨by
        have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this⟩
      ∀ x : HilbertDomain (3^n),
        congruenceSubgroupAverage (3^n) (congruenceImage (3^n) (3^(n-1)))
          (scalarInclusion (3^n) x) = 0 →
        (1/16:ℝ)*‖scalarInclusion (3^n) x‖^2 ≤ ‖gradientProjection (3^n) x‖^2 := by
  obtain ⟨n0, h0, h⟩ := exists_uniform_actual_last_kernel_dirichlet
  refine ⟨n0, h0, ?_⟩
  intro n hn
  letI : Fact (3 ≤ 3^n) := ⟨by
    have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this⟩
  intro x hx
  exact h n hn x ((congruenceAverage_zero_iff _ _ x).mpr hx)

#print axioms scalarInclusion_quotientDeck
#print axioms scalarInclusion_subgroupAverage
#print axioms scalarInclusion_congruenceAverage
#print axioms congruenceAverage_zero_iff
#print axioms rayleigh_lower_of_lastKernelFixed
#print axioms exists_uniform_actual_last_kernel_dirichlet
#print axioms exists_uniform_actual_scalar_last_kernel_dirichlet
end InitialGap.Continuation005
