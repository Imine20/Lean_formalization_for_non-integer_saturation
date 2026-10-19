import GraphInterpolation.ConcreteUniformFiveGapV1
import TowerSchreier

/-!
# The ORIGINAL five integral occurrences satisfy the actual Schreier interface

SOURCE_NOT_COMPILED. Actual all-level LEFT Poincare becomes RIGHT Poincare by
finite inversion reindexing, with the SAME gap. The list is then indexed by its
five original occurrence positions. Original modulus at depthu is3^(u+1).
No subgroup, group law, generator occurrence, probability denominator or spectral
hypothesis is substituted. The final positive uniform gap is obtained internally.
-/
namespace GraphInterpolation.ConcreteSchreierFiveGapV1
open ConductorTower20261016 FractionalDimension.ConductorRestriction
open GraphInterpolation.ConcreteUniformFiveGapV1
open scoped MatrixGroups BigOperators
noncomputable section

/-- The five ORIGINAL integral occurrences, with their labels retained. -/
def originalIntegralAlphabet (i : Fin 5) : TowerSchreier.ZSL := ambientList.get i

def originalInverse : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

theorem originalInverse_involutive : Function.Involutive originalInverse := by
  intro i
  fin_cases i <;> rfl

theorem originalIntegralAlphabet_inverse (i : Fin 5) :
    originalIntegralAlphabet (originalInverse i) = (originalIntegralAlphabet i)⁻¹ := by
  fin_cases i <;> simp [originalIntegralAlphabet, originalInverse, ambientList]

/-- The positive gap is selected once BEFORE every finite level and datum. -/
theorem exists_original_uniform_right_five_gap :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (n : ℕ) (f : G n → ℝ), (∑ x, f x) = 0 →
      delta * normSq f ≤ rightEnergy (reducedList n) f := by
  obtain ⟨delta, hdelta, _hsmall, hall⟩ := exists_original_uniform_five_poincare_gap
  refine ⟨delta, hdelta, ?_⟩
  intro n f hf
  have hz : (∑ x : G n, f (x⁻¹)) = 0 :=
    (Equiv.sum_comp (Equiv.inv (G n)) f).trans hf
  have hn : normSq (fun x : G n => f (x⁻¹)) = normSq f := by
    unfold normSq
    congr 1
    exact Equiv.sum_comp (Equiv.inv (G n)) (fun x => (f x) ^ 2)
  have hb := hall n (fun x => f (x⁻¹)) hz
  rwa [hn, energy_inversion] at hb

/-- Exact normalization and all five summands of the existing RIGHT Schreier form. -/
theorem original_schreier_energy (u : ℕ) (f : FractionalDimension.CongruenceTower.SL u → ℝ) :
    Schreier.energy (fun i => FractionalDimension.CongruenceTower.integerReduction u
      (originalIntegralAlphabet i)) f = rightEnergy (reducedList (u + 1)) f := by
  change Schreier.energy (fun i => integralReduction (u + 1) (originalIntegralAlphabet i)) f = _
  simp [Schreier.energy, rightEnergy, reducedList, ambientList, originalIntegralAlphabet,
    integralReduction, Fin.sum_univ_succ, Finset.sum_add_distrib]

/-- This is exactly the genuine uniform ambient premise used by the existing construction. -/
theorem exists_original_uniform_schreier_gap :
    ∃ delta : ℝ, 0 < delta ∧ ∀ u,
      Schreier.Poincare (fun i => FractionalDimension.CongruenceTower.integerReduction u
        (originalIntegralAlphabet i)) delta := by
  obtain ⟨delta, hdelta, hall⟩ := exists_original_uniform_right_five_gap
  refine ⟨delta, hdelta, ?_⟩
  intro u f hf
  have hb := hall (u + 1) f hf
  change delta * Schreier.normSq f ≤ _
  rw [original_schreier_energy]
  exact hb

end
end GraphInterpolation.ConcreteSchreierFiveGapV1
