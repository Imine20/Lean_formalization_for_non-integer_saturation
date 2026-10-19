import Auxiliary.LowEigenspace20261016.ActualComplexification
import InitialGap.IntegralPrimitiveConductor

/-! SOURCE-ONLY analytic/arithmetic composition. Finite dimensionality is DERIVED
for the actual fixed low weak eigenspace, then the proved original conductor
bound applies to its same-space complexification. This draft is uncompiled and
requires the independent LowEig3 and predecessor acceptances. No complex L2
identification or Hermitian norm is introduced. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace InitialGap.PrincipalWeakConductorDimension20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open PrincipalDeckHilbert20261016
open IntegralPrimitiveConductor20261016 (TrivialAt integralReduction exact_conductor_dimension)
open Auxiliary.LowEigenspace20261016

variable (n : ℕ) [Fact (3 ≤ 3^n)] (lam : ℝ)

/-- The genuine same-space complex action, viewed as a representation in linear
endomorphisms so the existing integral conductor theorem applies literally. -/
def complexEigenLinearRepresentation :
    Representation ℂ IntegralGroup (complexEigenspace (3^n) lam) where
  toFun g := (complexDeckRepresentation (3^n) lam g).toLinearMap
  map_one' := by
    simp
    rfl
  map_mul' g h := by simp

/-- Actual principal-subgroup triviality, not an abstract conductor certificate. -/
theorem complexEigen_trivialAt :
    TrivialAt n (complexEigenLinearRepresentation n lam) := by
  intro A hA
  have hgamma : A ∈ CongruenceSubgroup.Gamma (3^n) := hA
  change (complexDeck (3^n) lam A).toLinearMap = 1
  rw [complexDeck_gamma (3^n) lam ⟨A, hgamma⟩]
  rfl

/-- Movement in the original real form domain yields actual new conductor on
its same fixed weak eigenspace, through the proved real-to-complex injection. -/
theorem complexEigen_not_trivialAt_previous (u : weakEigenspace (3^n) lam)
    (A : IntegralGroup) (hA : A ∈ CongruenceSubgroup.Gamma (3^(n-1)))
    (hmove : hilbertDeckIsometry (3^n) A u ≠ (u : HilbertDomain (3^n))) :
    ¬ TrivialAt (n-1) (complexEigenLinearRepresentation n lam) := by
  intro hlow
  have hmod : integralReduction (n-1) A = 1 := hA
  have he := hlow A hmod
  have hm := moved_original_realVector (3^n) lam A u hmove
  change complexEigenLinearRepresentation n lam A (realVector (3^n) lam u) ≠
    realVector (3^n) lam u at hm
  apply hm
  rw [he]
  rfl

/-- The arithmetic lower bound for the dimension of the ACTUAL original low
weak eigenspace. No finite-dimensionality, movement, or compactness certificate
is used to manufacture the analytic space; movement is transparent natural
new-vector data, derived by PrincipalCongruenceWeakEigen for its actual minimum. -/
theorem actual_weak_eigenspace_conductor_dimension (hn : 2 ≤ n)
    (hlam : 0 ≤ lam) (hlt : lam < 1/8)
    (u : weakEigenspace (3^n) lam) (A : IntegralGroup)
    (hA : A ∈ CongruenceSubgroup.Gamma (3^(n-1)))
    (hmove : hilbertDeckIsometry (3^n) A u ≠ (u : HilbertDomain (3^n))) :
    3^n ≤ 324 * Module.finrank ℝ (weakEigenspace (3^n) lam) := by
  letI : FiniteDimensional ℂ (complexEigenspace (3^n) lam) :=
    actual_complexEigenspace_finiteDimensional (3^n) lam hlam hlt
  have h := exact_conductor_dimension n hn (complexEigenLinearRepresentation n lam)
    ⟨complexEigen_trivialAt n lam,
      complexEigen_not_trivialAt_previous n lam u A hA hmove⟩
  rw [actual_complex_finrank (3^n) lam] at h
  exact h

end InitialGap.PrincipalWeakConductorDimension20261016
