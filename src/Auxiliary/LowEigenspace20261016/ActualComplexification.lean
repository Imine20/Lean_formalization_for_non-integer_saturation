import Auxiliary.LowEigenspace20261016.ActualDeck
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
open scoped TensorProduct
namespace Auxiliary.LowEigenspace20261016
open InitialGap.AnalyticDensity20261016
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)] (lam : ℝ)

/-- Extension of scalars of the actual real weak eigenspace. -/
abbrev complexEigenspace := ℂ ⊗[ℝ] (weakEigenspace N lam)

/-- The canonical real-linear injection, with no basis or dimension certificate. -/
def realVector : weakEigenspace N lam →ₗ[ℝ] complexEigenspace N lam :=
  TensorProduct.mk ℝ ℂ (weakEigenspace N lam) 1

/-- Real part in the left tensor factor gives a left inverse to the canonical map. -/
def realPart : complexEigenspace N lam →ₗ[ℝ] weakEigenspace N lam :=
  (TensorProduct.lid ℝ (weakEigenspace N lam)).toLinearMap.comp
    (TensorProduct.map Complex.reLm (LinearMap.id : weakEigenspace N lam →ₗ[ℝ] _))

@[simp] theorem realPart_realVector (u : weakEigenspace N lam) :
    realPart N lam (realVector N lam u) = u := by
  simp [realPart, realVector]

theorem realVector_injective : Function.Injective (realVector N lam) := by
  intro u v h
  simpa only [realPart_realVector] using congrArg (realPart N lam) h

/-- Full complex-linear ambient action on this same tensor product. -/
def complexDeck (g : IntegralGroup) : complexEigenspace N lam ≃ₗ[ℂ] complexEigenspace N lam :=
  LinearEquiv.baseChange ℝ ℂ _ _ (eigenDeck N lam g)

@[simp] theorem complexDeck_tmul (g : IntegralGroup) (z : ℂ) (u : weakEigenspace N lam) :
    complexDeck N lam g (z ⊗ₜ[ℝ] u) = z ⊗ₜ[ℝ] (eigenDeck N lam g u) := rfl

def complexDeckRepresentation : IntegralGroup →*
    (complexEigenspace N lam ≃ₗ[ℂ] complexEigenspace N lam) where
  toFun := complexDeck N lam
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    ext u
    change (1 : ℂ) ⊗ₜ[ℝ] (eigenDeck N lam 1 u) = (1 : ℂ) ⊗ₜ[ℝ] u
    rw [show eigenDeck N lam 1 = 1 from (eigenDeckRepresentation N lam).map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    ext u
    change (1 : ℂ) ⊗ₜ[ℝ] (eigenDeck N lam (g*h) u) =
      (1 : ℂ) ⊗ₜ[ℝ] (eigenDeck N lam g (eigenDeck N lam h u))
    rw [show eigenDeck N lam (g*h) = eigenDeck N lam g * eigenDeck N lam h
      from (eigenDeckRepresentation N lam).map_mul g h]
    rfl

@[simp] theorem complexDeck_realVector (g : IntegralGroup) (u : weakEigenspace N lam) :
    complexDeck N lam g (realVector N lam u) = realVector N lam (eigenDeck N lam g u) := rfl

/-- An actual moved real vector stays moved in the genuine complexification. -/
theorem moved_realVector (g : IntegralGroup) (u : weakEigenspace N lam)
    (h : eigenDeck N lam g u ≠ u) :
    complexDeck N lam g (realVector N lam u) ≠ realVector N lam u := by
  rw [complexDeck_realVector]
  exact fun he => h (realVector_injective N lam he)

theorem complexDeck_gamma (g : CongruenceSubgroup.Gamma N) : complexDeck N lam g = 1 := by
  apply LinearEquiv.toLinearMap_injective
  ext u
  change (1 : ℂ) ⊗ₜ[ℝ] (eigenDeck N lam g u) = (1 : ℂ) ⊗ₜ[ℝ] u
  rw [eigenDeck_gamma]
  rfl

theorem complexDeck_neg_one : complexDeck N lam (-1) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  ext u
  change (1 : ℂ) ⊗ₜ[ℝ] (eigenDeck N lam (-1) u) = (1 : ℂ) ⊗ₜ[ℝ] u
  rw [eigenDeck_neg_one]
  rfl

local instance complexGammaNormal : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N

def quotientComplexDeckRepresentation : (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) →*
    (complexEigenspace N lam ≃ₗ[ℂ] complexEigenspace N lam) :=
  QuotientGroup.lift _ (complexDeckRepresentation N lam) (by
    intro g hg
    exact complexDeck_gamma N lam ⟨g,hg⟩)

@[simp] theorem quotientComplexDeckRepresentation_mk (g : IntegralGroup) :
    quotientComplexDeckRepresentation N lam (QuotientGroup.mk g) = complexDeck N lam g := rfl

theorem quotientComplexDeckRepresentation_neg_one :
    quotientComplexDeckRepresentation N lam (QuotientGroup.mk (-1 : IntegralGroup)) = 1 :=
  complexDeck_neg_one N lam

theorem moved_realVector_quotient (g : IntegralGroup) (u : weakEigenspace N lam)
    (h : eigenDeck N lam g u ≠ u) :
    quotientComplexDeckRepresentation N lam (QuotientGroup.mk g) (realVector N lam u) ≠
      realVector N lam u := moved_realVector N lam g u h

/-- Direct transport of movement measured in the original Hilbert domain. -/
theorem moved_original_realVector (g : IntegralGroup) (u : weakEigenspace N lam)
    (h : InitialGap.PrincipalDeckHilbert20261016.hilbertDeckIsometry N g u ≠
      (u : InitialGap.PrincipalGradientHilbertForm20261016.HilbertDomain N)) :
    complexDeck N lam g (realVector N lam u) ≠ realVector N lam u := by
  apply moved_realVector N lam g u
  intro he
  exact h (congrArg (fun v : weakEigenspace N lam =>
    (v : InitialGap.PrincipalGradientHilbertForm20261016.HilbertDomain N)) he)

/-- Finite dimension is inherited only after the actual analytic proof. -/
theorem actual_complexEigenspace_finiteDimensional (hlam : 0 ≤ lam) (hlt : lam < 1/8) :
    FiniteDimensional ℂ (complexEigenspace N lam) := by
  letI := actual_weakEigenspace_finiteDimensional N lam hlam hlt
  infer_instance

/-- Extension of scalars preserves dimension, including the zero eigenspace case. -/
theorem actual_complex_finrank :
    Module.finrank ℂ (complexEigenspace N lam) = Module.finrank ℝ (weakEigenspace N lam) :=
  Module.finrank_baseChange

end Auxiliary.LowEigenspace20261016
