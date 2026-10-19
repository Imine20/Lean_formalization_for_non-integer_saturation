import InitialGap.PrincipalWeakL2OrthonormalFamily
import InitialGap.PrincipalWeakConductorDimension

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace InitialGap.PrincipalWeakL2OrthonormalFamily20261016
open Auxiliary.LowEigenspace20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalDeckHilbert20261016
open InitialGap.AnalyticDensity20261016

theorem exists_conductor_scalar_orthonormal_weak_family
    (n : ℕ) [Fact (3 ≤ 3^n)] (lam : ℝ) (hn : 2 ≤ n)
    (hlam : 0 ≤ lam) (hlt : lam < 1/8)
    (u : weakEigenspace (3^n) lam) (A : IntegralGroup)
    (hA : A ∈ CongruenceSubgroup.Gamma (3^(n-1)))
    (hmove : hilbertDeckIsometry (3^n) A u ≠ (u : HilbertDomain (3^n))) :
    ∃ f : Fin (Module.finrank ℝ (weakEigenspace (3^n) lam)) → HilbertDomain (3^n),
      Orthonormal ℝ (fun i => scalarInclusion (3^n) (f i)) ∧
      (∀ i, f i ∈ weakEigenspace (3^n) lam) ∧
      (∀ i, energyBilinear (3^n) (f i) (f i) = lam) ∧
      (∀ i, ‖scalarInclusion (3^n) (f i)‖ = 1) ∧
      3^n ≤ 324 * Fintype.card (Fin (Module.finrank ℝ (weakEigenspace (3^n) lam))) := by
  obtain ⟨f, ho, hw, he, hm⟩ := exists_scalar_orthonormal_weak_family (3^n) lam hlam hlt
  refine ⟨f, ho, hw, he, hm, ?_⟩
  simpa only [Fintype.card_fin] using
    PrincipalWeakConductorDimension20261016.actual_weak_eigenspace_conductor_dimension
      n lam hn hlam hlt u A hA hmove

#print axioms exists_conductor_scalar_orthonormal_weak_family
end InitialGap.PrincipalWeakL2OrthonormalFamily20261016
