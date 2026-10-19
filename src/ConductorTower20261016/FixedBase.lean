import ConductorTower20261016.FixedGenerators
import ConductorTower20261016.Adjacency
import ConductorTower20261016.RightEnergy

open scoped BigOperators MatrixGroups
namespace ConductorTower20261016
open FractionalDimension.ConductorRestriction
noncomputable section

def integralReduction (n : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ →* G n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n)))


/-- Fixed-level Poincare control for the exact five actual occurrences.
There is no quantifier asserting a common gap for different levels. -/
theorem fixed_base_poincare (n : ℕ) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ f : G n → ℝ, (∑ x, f x) = 0 →
      gap * normSq f ≤ energy (reducedList n) f := by
  letI : NeZero (3^n) := ⟨by positivity⟩
  exact finite_poincare (reducedList n) (reducedList_inv n) (reducedList_generates n)

/-- The exact normalized adjacency form of the same fixed-level estimate. -/
theorem fixed_base_adjacency (n : ℕ) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ f : G n → ℝ, (∑ x, f x) = 0 →
      gap * normSq f ≤
        (∑ x, f x * (f x - adjacency (reducedList n) f x)) / Fintype.card (G n) := by
  obtain ⟨gap, hp, hh⟩ := fixed_base_poincare n
  refine ⟨gap, hp, fun f hf => ?_⟩
  rw [← energy_eq_adjacency (reducedList n) (by rw [reducedList_length]; decide)]
  exact hh f hf

theorem fixed_base_right_poincare (n : ℕ) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ f : G n → ℝ, (∑ x, f x) = 0 →
      gap * normSq f ≤ rightEnergy (reducedList n) f := by
  exact finite_right_poincare (reducedList n) (reducedList_inv n) (reducedList_generates n)

/-- A direct finite-sum interface retaining the five occurrences, including -I.
This is the left-translation convention used by InitialGap.FixedAmbient. -/
theorem fixed_base_five_energy (n : ℕ) (f : G n → ℝ) :
    energy (reducedList n) f =
      (∑ x : G n, ((f (integralReduction n ModularGroup.S * (x : G n)) - f (x : G n))^2 +
        (f (integralReduction n (ModularGroup.S⁻¹) * (x : G n)) - f (x : G n))^2 +
        (f (integralReduction n ModularGroup.T * (x : G n)) - f (x : G n))^2 +
        (f (integralReduction n (ModularGroup.T⁻¹) * (x : G n)) - f (x : G n))^2 +
        (f (integralReduction n (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) * (x : G n)) - f (x : G n))^2)) /
        (10 * (Fintype.card (G n) : ℝ)) := by
  simp [energy, rawEnergy, reducedList, ambientList, displacement,
    Finset.sum_add_distrib, integralReduction]
  congr 1 <;> ring
end
end ConductorTower20261016
