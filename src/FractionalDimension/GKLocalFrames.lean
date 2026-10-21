import FractionalDimension.GKLocalSparse

/-! Ordered independent-tuple counts for subsequent Grassmannian enumeration.
The induction follows Mathlib's GeneralLinearGroup/Card.lean (Lanard et al.),
whose compiled object is not in the frozen dependency closure. No dependency
object is compiled or changed; this proof is checked in this owned module. -/
namespace FractionalDimension.GKLocalExistence
open scoped BigOperators
open LinearMap Module

section Frames
variable {F V : Type*} [DivisionRing F] [Fintype F]
  [AddCommGroup V] [Module F V] [Finite V]

attribute [local instance] Fintype.ofFinite in
open Fintype in
/-- Exact ordered independent-tuple count over a finite division ring. -/
theorem independentTuple_card {k : ℕ} (hk : k ≤ Module.finrank F V) :
    Nat.card {s : Fin k → V // LinearIndependent F s} =
      ∏ i : Fin k, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ i.val) := by
  rw [Nat.card_eq_fintype_card]
  induction k with
  | zero =>
      have : Unique {s : Fin 0 → V // (⊤ : Submodule F (Fin 0 →₀ F)) = ⊥} :=
        uniqueOfSubsingleton ⟨0, Subsingleton.elim ..⟩
      simp_rw [linearIndependent_iff_ker, Finsupp.linearCombination_fin_zero, ker_zero,
        Finset.univ_eq_empty, Finset.prod_empty, card_unique]
  | succ k ih =>
      have hc (s : {s : Fin k → V // LinearIndependent F s}) :
          card ((Submodule.span F (Set.range (s : Fin k → V)))ᶜ : Set V) =
            Fintype.card F ^ Module.finrank F V - Fintype.card F ^ k := by
        rw [card_compl_set, Module.card_eq_pow_finrank (K := F)
          (V := ((Submodule.span F (Set.range (s : Fin k → V))) : Set V))]
        simp only [SetLike.coe_sort_coe, finrank_span_eq_card s.2, card_fin]
        rw [Module.card_eq_pow_finrank (K := F)]
      simp [card_congr (equiv_linearIndependent k), sum_congr _ _ hc,
        ih (Nat.le_of_succ_le hk), mul_comm, Fin.prod_univ_succAbove _ (Fin.last k),
        -Set.fintypeCard_eq_ncard]

/-- A binary k-subspace has exactly this many ordered bases. -/
theorem binary_basisTuple_card {K : Type*} [Fintype K]
    (U : Submodule F2 (K → F2)) :
    Nat.card {s : Fin (Module.finrank F2 U) → U // LinearIndependent F2 s} =
      ∏ i : Fin (Module.finrank F2 U), (2 ^ Module.finrank F2 U - 2 ^ i.val) := by
  simpa [F2] using (independentTuple_card (F := F2) (V := U) le_rfl)

end Frames
end FractionalDimension.GKLocalExistence
