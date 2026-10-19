import Auxiliary.LowEigenspace20261016.ActualEigenspace
import InitialGap.PrincipalDeckCentralEven

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace Auxiliary.LowEigenspace20261016
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalDeckHilbert20261016
open InitialGap.PrincipalDeckLp20261016
open InitialGap.PrincipalDeckCentralEven20261016
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)] (lam : ℝ)

/-- Invariance uses every test vector, pulled back by the actual inverse deck map. -/
theorem hilbertDeck_mem_weakEigenspace (g : IntegralGroup) (u : weakEigenspace N lam) :
    hilbertDeckIsometry N g u ∈ weakEigenspace N lam := by
  intro v
  let w := hilbertDeckIsometry N g⁻¹ v
  have hw : hilbertDeckIsometry N g w = v := by
    dsimp [w]
    rw [← hilbertDeck_mul, mul_inv_cancel, hilbertDeck_one]
  rw [← hw, hilbertDeck_energyBilinear, u.property w]
  rw [scalarInclusion_hilbertDeck N g (u : HilbertDomain N),
    scalarInclusion_hilbertDeck N g w, (deckLpAction N ℝ ℝ g).inner_map_map]

/-- Restriction of the actual full integral ambient action to the same eigenspace. -/
def eigenDeck (g : IntegralGroup) : weakEigenspace N lam ≃ₗ[ℝ] weakEigenspace N lam where
  toFun u := ⟨hilbertDeckIsometry N g u, hilbertDeck_mem_weakEigenspace N lam g u⟩
  invFun u := ⟨hilbertDeckIsometry N g⁻¹ u, hilbertDeck_mem_weakEigenspace N lam g⁻¹ u⟩
  left_inv u := by
    apply Subtype.ext
    exact (hilbertDeck_mul N g⁻¹ g u).symm.trans (by rw [inv_mul_cancel, hilbertDeck_one])
  right_inv u := by
    apply Subtype.ext
    exact (hilbertDeck_mul N g g⁻¹ u).symm.trans (by rw [mul_inv_cancel, hilbertDeck_one])
  map_add' u v := by apply Subtype.ext; exact map_add (hilbertDeckIsometry N g) (u : HilbertDomain N) (v : HilbertDomain N)
  map_smul' c u := by apply Subtype.ext; exact map_smul (hilbertDeckIsometry N g) c (u : HilbertDomain N)

@[simp] theorem eigenDeck_coe (g : IntegralGroup) (u : weakEigenspace N lam) :
    (eigenDeck N lam g u : HilbertDomain N) = hilbertDeckIsometry N g u := rfl

def eigenDeckRepresentation : IntegralGroup →* (weakEigenspace N lam ≃ₗ[ℝ] weakEigenspace N lam) where
  toFun := eigenDeck N lam
  map_one' := by
    apply LinearEquiv.ext
    intro u
    apply Subtype.ext
    exact hilbertDeck_one N u
  map_mul' g h := by
    apply LinearEquiv.ext
    intro u
    apply Subtype.ext
    exact hilbertDeck_mul N g h u

theorem eigenDeck_gamma (g : CongruenceSubgroup.Gamma N) : eigenDeck N lam g = 1 := by
  apply LinearEquiv.ext
  intro u
  apply Subtype.ext
  exact hilbertDeck_gamma N g u

theorem eigenDeck_neg_one : eigenDeck N lam (-1) = 1 := by
  apply LinearEquiv.ext
  intro u
  apply Subtype.ext
  exact hilbertDeck_neg_one N u

local instance gammaNormal : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N

theorem gamma_le_eigenDeck_kernel : CongruenceSubgroup.Gamma N ≤ (eigenDeckRepresentation N lam).ker := by
  intro g hg
  exact eigenDeck_gamma N lam ⟨g,hg⟩

/-- Descent through the actual congruence kernel, without claiming -I is in Gamma N. -/
def quotientEigenDeckRepresentation : (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) →*
    (weakEigenspace N lam ≃ₗ[ℝ] weakEigenspace N lam) :=
  QuotientGroup.lift _ (eigenDeckRepresentation N lam) (gamma_le_eigenDeck_kernel N lam)

@[simp] theorem quotientEigenDeckRepresentation_mk (g : IntegralGroup) :
    quotientEigenDeckRepresentation N lam (QuotientGroup.mk g) = eigenDeck N lam g := rfl

theorem quotientEigenDeckRepresentation_neg_one :
    quotientEigenDeckRepresentation N lam (QuotientGroup.mk (-1 : IntegralGroup)) = 1 :=
  eigenDeck_neg_one N lam

omit [Fact (3 ≤ N)] in
/-- The descended ambient quotient is genuinely finite. -/
theorem actual_ambient_quotient_finite : Finite (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) :=
  inferInstance

end Auxiliary.LowEigenspace20261016
