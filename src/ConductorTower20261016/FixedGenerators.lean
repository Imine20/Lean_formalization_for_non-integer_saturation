import ConductorTower20261016.Reduction
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

namespace ConductorTower20261016
open Matrix
open scoped MatrixGroups
open FractionalDimension.ConductorRestriction

def ambientList : List SL(2, ℤ) :=
  [ModularGroup.S, ModularGroup.S⁻¹, ModularGroup.T, ModularGroup.T⁻¹, -1]

def reducedList (n : ℕ) : List (G n) :=
  ambientList.map (SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n))))

theorem reducedList_length (n : ℕ) : (reducedList n).length = 5 := rfl

theorem ambientList_inv (a : SL(2, ℤ)) (ha : a ∈ ambientList) : a⁻¹ ∈ ambientList := by
  simp only [ambientList, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp

theorem reducedList_inv (n : ℕ) (a : G n) (ha : a ∈ reducedList n) :
    a⁻¹ ∈ reducedList n := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨b⁻¹, ambientList_inv b hb, map_inv _ b⟩

/-- The fixed five actual matrix occurrences generate the entire actual finite group. -/
theorem reducedList_generates (n : ℕ) :
    Subgroup.closure {g | g ∈ reducedList n} = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨B, rfl⟩ := integral_lift n g
  let H := Subgroup.closure {g | g ∈ reducedList n}
  have hh : ∀ B : SL(2, ℤ),
      SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n))) B ∈ H := by
    intro B
    have hB : B ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]
      trivial
    apply Subgroup.closure_induction (p := fun B _ =>
      SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n))) B ∈ H) ?_ ?_ ?_ ?_ hB
    · intro x hx
      apply Subgroup.subset_closure
      apply List.mem_map.mpr
      refine ⟨x, ?_, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [ambientList]
    · simpa using H.one_mem
    · intro x y _ _ hx hy
      simpa using H.mul_mem hx hy
    · intro x _ hx
      simpa using H.inv_mem hx
  exact hh B
end ConductorTower20261016
