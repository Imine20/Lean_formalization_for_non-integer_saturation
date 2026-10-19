import InitialGap.PrincipalDeckAverage

noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
namespace Auxiliary.FiniteAverageBilinear20261016
open Auxiliary.FiniteHilbertAverage20261016
variable {G H : Type*} [Group G] [Fintype G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [Fintype G] in
/-- Invariance converts the first action to the inverse action in the second argument. -/
theorem action_bilinear_inverse (ρ : G →* (H ≃ₗᵢ[ℝ] H))
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (g : G) (x y : H) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  have h := hB g x (ρ g⁻¹ y)
  have he : ρ g (ρ g⁻¹ y) = y := by
    rw [← action_mul, mul_inv_cancel, map_one]
    rfl
  rw [he] at h
  exact h

/-- This algebraic lemma assumes natural invariance, not a compactness or spectral certificate. -/
theorem average_bilinear (ρ : G →* (H ≃ₗᵢ[ℝ] H))
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x y : H) :
    B (average ρ x) y = B x (average ρ y) := by
  classical
  rw [average_apply, average_apply]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  simp_rw [action_bilinear_inverse ρ B hB]
  exact Equiv.sum_comp (Equiv.inv G) (fun g : G => B x (ρ g y))

 theorem average_bilinear_complement (ρ : G →* (H ≃ₗᵢ[ℝ] H))
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x y : H) :
    B (x-average ρ x) (average ρ y) = 0 := by
  calc
    B (x-average ρ x) (average ρ y) =
        B x (average ρ y) - B (average ρ x) (average ρ y) := by
      rw [map_sub, LinearMap.sub_apply]
    _ = B x (average ρ y) - B x (average ρ (average ρ y)) := by
      rw [average_bilinear ρ B hB]
    _ = 0 := by rw [average_idempotent, sub_self]

end Auxiliary.FiniteAverageBilinear20261016

namespace InitialGap.PrincipalDeckAverageEnergy20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016 PrincipalClosedGradient20261016
open PrincipalDeckHilbert20261016 PrincipalDeckAverage20261016
open Auxiliary.FiniteHilbertAverage20261016 Auxiliary.FiniteAverageBilinear20261016
variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
local instance gammaNormal : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- Actual original energy, algebraically packaged without adding any hypothesis. -/
def energyLinearForm : HilbertDomain N →ₗ[ℝ] HilbertDomain N →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := energyBilinear N x
      map_add' := by intro y z; simp [energyBilinear, map_add]
      map_smul' := by intro c y; simp [energyBilinear, map_smul] }
  map_add' := by intro x y; ext z; simp [energyBilinear, map_add]
  map_smul' := by intro c x; ext y; simp [energyBilinear, map_smul]

/-- Actual original scalar mass pairing, with its unchanged quotient measure. -/
def scalarLinearForm : HilbertDomain N →ₗ[ℝ] HilbertDomain N →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => inner ℝ (scalarInclusion N x) (scalarInclusion N y)
      map_add' := by intro y z; simp [map_add, inner_add_right]
      map_smul' := by intro c y; simp [map_smul, inner_smul_right] }
  map_add' := by intro x y; ext z; simp [map_add, inner_add_left]
  map_smul' := by intro c x; ext y; simp [map_smul, inner_smul_left]

 theorem quotientDeck_energy (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N)
    (x y : HilbertDomain N) :
    energyBilinear N (quotientHilbertDeckRepresentation N g x)
      (quotientHilbertDeckRepresentation N g y) = energyBilinear N x y := by
  induction g using Quotient.inductionOn with
  | h g => exact hilbertDeck_energyBilinear N g x y

 theorem quotientDeck_scalar (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N)
    (x y : HilbertDomain N) :
    inner ℝ (scalarInclusion N (quotientHilbertDeckRepresentation N g x))
      (scalarInclusion N (quotientHilbertDeckRepresentation N g y)) =
      inner ℝ (scalarInclusion N x) (scalarInclusion N y) := by
  have h := (quotientHilbertDeckRepresentation N g).inner_map_map x y
  have hd1 : inner ℝ (quotientHilbertDeckRepresentation N g x)
      (quotientHilbertDeckRepresentation N g y) =
      inner ℝ (scalarInclusion N (quotientHilbertDeckRepresentation N g x))
        (scalarInclusion N (quotientHilbertDeckRepresentation N g y)) +
      energyBilinear N (quotientHilbertDeckRepresentation N g x)
        (quotientHilbertDeckRepresentation N g y) :=
    inner_eq_scalar_add_energy N _ _
  have hd0 : inner ℝ x y = inner ℝ (scalarInclusion N x) (scalarInclusion N y) +
      energyBilinear N x y := inner_eq_scalar_add_energy N x y
  have he := quotientDeck_energy N g x y
  linarith only [h, hd1, hd0, he]

 theorem deckAverage_energy (x y : HilbertDomain N) :
    energyBilinear N (deckAverage N x) y = energyBilinear N x (deckAverage N y) :=
  average_bilinear (quotientHilbertDeckRepresentation N) (energyLinearForm N)
    (quotientDeck_energy N) x y

 theorem deckAverage_scalar (x y : HilbertDomain N) :
    inner ℝ (scalarInclusion N (deckAverage N x)) (scalarInclusion N y) =
      inner ℝ (scalarInclusion N x) (scalarInclusion N (deckAverage N y)) :=
  average_bilinear (quotientHilbertDeckRepresentation N) (scalarLinearForm N)
    (quotientDeck_scalar N) x y

 theorem deckAverage_energy_complement (x y : HilbertDomain N) :
    energyBilinear N (x-deckAverage N x) (deckAverage N y) = 0 :=
  average_bilinear_complement (quotientHilbertDeckRepresentation N) (energyLinearForm N)
    (quotientDeck_energy N) x y

 theorem deckAverage_scalar_complement (x y : HilbertDomain N) :
    inner ℝ (scalarInclusion N (x-deckAverage N x))
      (scalarInclusion N (deckAverage N y)) = 0 :=
  average_bilinear_complement (quotientHilbertDeckRepresentation N) (scalarLinearForm N)
    (quotientDeck_scalar N) x y

 theorem deckAverage_inner (x y : HilbertDomain N) :
    inner ℝ (deckAverage N x) y = inner ℝ x (deckAverage N y) := by
  calc
    inner ℝ (deckAverage N x) y =
        inner ℝ (scalarInclusion N (deckAverage N x)) (scalarInclusion N y) +
          energyBilinear N (deckAverage N x) y := inner_eq_scalar_add_energy N _ _
    _ = inner ℝ (scalarInclusion N x) (scalarInclusion N (deckAverage N y)) +
          energyBilinear N x (deckAverage N y) := by
      rw [deckAverage_scalar N x y, deckAverage_energy N x y]
    _ = inner ℝ x (deckAverage N y) := (inner_eq_scalar_add_energy N _ _).symm

end InitialGap.PrincipalDeckAverageEnergy20261016
