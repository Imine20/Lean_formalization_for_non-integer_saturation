import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConductorTower20261016
variable {G : Type*} [Group G]

/-- Inverse closure refers to membership; occurrence multiplicities are untouched. -/
theorem generating_words (s : List G)
    (hinv : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : Subgroup.closure {g | g ∈ s} = ⊤) (g : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure {g | g ∈ s} := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨u ++ v, by simpa only [List.mem_append, or_imp] using fun a => ⟨hu a, hv a⟩,
      List.prod_append⟩
  | inv x _ hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨(w.map fun a => a⁻¹).reverse, ?_, (List.prod_inv_reverse w).symm⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact hinv b (hw b hb)

/-- Finiteness gives a common finite word bound, also for the singleton group. -/
theorem bounded_generating_words [Fintype G] (s : List G)
    (hinv : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : Subgroup.closure {g | g ∈ s} = ⊤) :
    ∃ L : ℕ, ∀ g : G, ∃ w : List G,
      (∀ a ∈ w, a ∈ s) ∧ w.prod = g ∧ w.length ≤ L := by
  classical
  choose w hw hp using generating_words s hinv hgen
  refine ⟨∑ g : G, (w g).length, fun g => ⟨w g, hw g, hp g, ?_⟩⟩
  exact Finset.single_le_sum (f := fun g => (w g).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
end ConductorTower20261016
