import ConductorTower20261016.FiniteEnergy

open scoped BigOperators
namespace ConductorTower20261016
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

/-- Normalized real adjacency; every list occurrence contributes separately. -/
def adjacency (s : List G) (f : G → ℝ) (x : G) : ℝ :=
  (s.map (fun a => f (a*x))).sum / s.length

lemma displacement_expand (a : G) (f : G → ℝ) :
    displacement a f = 2 * (∑ x, (f x)^2) - 2 * ∑ x, f x * f (a*x) := by
  unfold displacement
  simp_rw [show ∀ x : G, (f (a*x)-f x)^2 =
    (f (a*x))^2 + (f x)^2 - 2*(f x*f (a*x)) by intro x; ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_left_translate a (fun x => (f x)^2)]
  ring

lemma rawEnergy_expand (s : List G) (f : G → ℝ) :
    rawEnergy s f = 2 * (s.length : ℝ) * (∑ x, (f x)^2) -
      2 * ∑ x, f x * (s.map (fun a => f (a*x))).sum := by
  induction s with
  | nil => simp [rawEnergy]
  | cons a s ih =>
    simp only [rawEnergy, List.map_cons, List.sum_cons] at ih ⊢
    rw [displacement_expand, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add,
      Finset.sum_add_distrib]
    ring

/-- Exact adjacency/Dirichlet identity with counting probability normalization. -/
theorem energy_eq_adjacency (s : List G) (hs : s.length ≠ 0) (f : G → ℝ) :
    energy s f = (∑ x, f x * (f x - adjacency s f x)) / Fintype.card G := by
  have hlen : (s.length : ℝ) ≠ 0 := by exact_mod_cast hs
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold energy adjacency
  rw [rawEnergy_expand]
  simp_rw [mul_sub, ← mul_div_assoc, ← pow_two]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  field_simp
  <;> ring

/-- Empty adjacency has zero energy; generation then forces all mean-zero
functions to have zero norm, as covered by finite_poincare. -/
theorem empty_energy (f : G → ℝ) : energy ([] : List G) f = 0 := by
  simp [energy, rawEnergy]
end
end ConductorTower20261016
