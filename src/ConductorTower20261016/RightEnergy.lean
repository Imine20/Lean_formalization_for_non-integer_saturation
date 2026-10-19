import ConductorTower20261016.FiniteEnergy
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace ConductorTower20261016
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def rightEnergy (s : List G) (f : G → ℝ) : ℝ :=
  (s.map (fun a => ∑ x, (f (x*a)-f x)^2)).sum /
    (2 * (Fintype.card G : ℝ) * s.length)

/-- Exact sum interface of Schreier.energy for the occurrence index Fin s.length. -/
theorem rightEnergy_indexed (s : List G) (f : G → ℝ) :
    rightEnergy s f =
      (∑ x : G, ∑ i : Fin s.length, (f (x*s[i])-f x)^2) /
        (2 * (Fintype.card G : ℝ) * Fintype.card (Fin s.length)) := by
  unfold rightEnergy
  congr 1
  · rw [← List.ofFn_getElem_eq_map s (fun a => ∑ x, (f (x*a)-f x)^2), List.sum_ofFn]
    exact Finset.sum_comm
  · simp

lemma displacement_inversion (a : G) (f : G → ℝ) :
    displacement a (fun x => f (x⁻¹)) = ∑ x, (f (x*a)-f x)^2 := by
  unfold displacement
  calc
    (∑ x, (f ((a*x)⁻¹)-f (x⁻¹))^2) = ∑ x, (f (x*a⁻¹)-f x)^2 := by
      rw [← Equiv.sum_comp (Equiv.inv G) (fun x => (f (x*a⁻¹)-f x)^2)]
      simp
    _ = ∑ x, (f (x*a)-f x)^2 := by
      rw [← sum_right_translate a (fun x => (f (x*a⁻¹)-f x)^2)]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      apply Finset.sum_congr rfl
      intro x _
      ring

lemma energy_inversion (s : List G) (f : G → ℝ) :
    energy s (fun x => f (x⁻¹)) = rightEnergy s f := by
  simp only [energy, rawEnergy, displacement_inversion, rightEnergy]

/-- The right-translation convention used by Schreier.energy, with exactly its
counting-probability denominator, and retaining all list occurrences. -/
theorem finite_right_poincare (s : List G)
    (hinv : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : Subgroup.closure {g | g ∈ s} = ⊤) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ f : G → ℝ, (∑ x, f x) = 0 →
      gap * normSq f ≤ rightEnergy s f := by
  obtain ⟨gap, hp, hh⟩ := finite_poincare s hinv hgen
  refine ⟨gap, hp, fun f hf => ?_⟩
  have hz : (∑ x : G, f (x⁻¹)) = 0 := by
    exact (Equiv.sum_comp (Equiv.inv G) f).trans hf
  have hn : normSq (fun x => f (x⁻¹)) = normSq f := by
    unfold normSq
    congr 1
    exact Equiv.sum_comp (Equiv.inv G) (fun x => (f x)^2)
  have hb := hh (fun x => f (x⁻¹)) hz
  rwa [hn, energy_inversion] at hb
end
end ConductorTower20261016
