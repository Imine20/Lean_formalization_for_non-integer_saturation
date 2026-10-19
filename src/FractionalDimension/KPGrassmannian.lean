import FractionalDimension.GKLocalGrassmannian
import FractionalDimension.GKLocalSparse

namespace FractionalDimension.KPGrassmannian
open GKDistance GKLocalExistence
open scoped BigOperators
variable {K : Type*} [Fintype K]

/-- Coordinates identify subspaces inside V with subspaces of a binary space
of length dim V. This is a counting equivalence, without random-code assumptions. -/
noncomputable def withinCoordinates (V : Submodule F2 (K → F2)) :
    Submodule F2 (Fin (Module.finrank F2 V) → F2) ≃o
      {W : Submodule F2 (K → F2) // W ≤ V} :=
  (Submodule.orderIsoMapComap (Module.finBasis F2 V).equivFun.symm).trans
    (Submodule.MapSubtype.orderIso V)

theorem withinCoordinates_finrank (V : Submodule F2 (K → F2))
    (W : Submodule F2 (Fin (Module.finrank F2 V) → F2)) :
    Module.finrank F2 (withinCoordinates V W).val = Module.finrank F2 W := by
  change Module.finrank F2 ((W.map (Module.finBasis F2 V).equivFun.symm.toLinearMap).map V.subtype) = _
  rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]

/-- Exact reduction of an internal Grassmannian to the coordinate Grassmannian. -/
theorem subspacesWithin_card (V : Submodule F2 (K → F2)) (k : ℕ) :
    (subspacesWithin V k).card =
      (subspacesWithin (⊤ : Submodule F2 (Fin (Module.finrank F2 V) → F2)) k).card := by
  classical
  symm
  apply Finset.card_bij (fun W _ => (withinCoordinates V W).val)
  · intro W hW
    have hd : Module.finrank F2 W = k := by simpa [subspacesWithin] using hW
    simpa [subspacesWithin, withinCoordinates_finrank] using
      (show (withinCoordinates V W).val ≤ V ∧ Module.finrank F2 (withinCoordinates V W).val = k from
        ⟨(withinCoordinates V W).property, (withinCoordinates_finrank V W).trans hd⟩)
  · intro W hW X hX he
    exact (withinCoordinates V).injective (Subtype.ext he)
  · intro W hW
    have hh : W ≤ V ∧ Module.finrank F2 W = k := by simpa [subspacesWithin] using hW
    let X := (withinCoordinates V).symm ⟨W, hh.1⟩
    have he : (withinCoordinates V X).val = W := by simp [X]
    refine ⟨X, ?_, he⟩
    have hd : Module.finrank F2 X = k := by
      rw [← withinCoordinates_finrank V X, he, hh.2]
    simpa [subspacesWithin] using hd

/-- Gaussian bound inside an arbitrary actual subspace. -/
theorem subspacesWithin_card_le (V : Submodule F2 (K → F2)) (k : ℕ)
    (hk : k ≤ Module.finrank F2 V) :
    (subspacesWithin V k).card ≤ 2 ^ ((Module.finrank F2 V - k + 1) * k) := by
  rw [subspacesWithin_card]
  simpa using grassmannian_card_le (K := Fin (Module.finrank F2 V)) k (by simpa using hk)

end FractionalDimension.KPGrassmannian
