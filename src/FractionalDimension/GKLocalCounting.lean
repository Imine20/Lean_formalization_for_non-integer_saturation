import FractionalDimension.GKLocalExistence

/-! Exact counting in the unconditioned binary parity-check ensemble.
No assertion about uniformly sampled fixed-dimensional kernels is made here. -/
namespace FractionalDimension.GKLocalExistence
open scoped BigOperators
open GKDistance

section ParityChecks
variable {K L : Type*} [Fintype K] [Fintype L]

noncomputable local instance : DecidableEq ((K → F2) →ₗ[F2] (L → F2)) := Classical.decEq _

local instance : Finite (Submodule F2 (K → F2)) :=
  Finite.of_injective (fun U => (U : Set (K → F2))) SetLike.coe_injective

/-- Maps annihilating a fixed subspace are precisely maps out of its quotient. -/
noncomputable def annihilatingEquiv (U : Submodule F2 (K → F2)) :
    {f : (K → F2) →ₗ[F2] (L → F2) // U ≤ LinearMap.ker f} ≃
      (((K → F2) ⧸ U) →ₗ[F2] (L → F2)) where
  toFun f := U.liftQ f.val f.property
  invFun g := ⟨g.comp U.mkQ, by
    intro x hx
    change g (U.mkQ x) = 0
    have h : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    rw [h, map_zero]⟩
  left_inv f := by
    apply Subtype.ext
    exact U.liftQ_mkQ f.val f.property
  right_inv g := by
    ext x
    rfl

/-- Exact number of binary parity-check maps that kill a fixed subspace. -/
theorem card_annihilating (U : Submodule F2 (K → F2)) :
    Nat.card {f : (K → F2) →ₗ[F2] (L → F2) // U ≤ LinearMap.ker f} =
      2 ^ ((Fintype.card K - Module.finrank F2 U) * Fintype.card L) := by
  classical
  rw [Nat.card_congr (annihilatingEquiv (L := L) U)]
  letI : Finite ((K → F2) ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
  letI := Fintype.ofFinite ((K → F2) ⧸ U)
  letI : Finite ((((K → F2) ⧸ U) →ₗ[F2] (L → F2))) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI := Fintype.ofFinite ((((K → F2) ⧸ U) →ₗ[F2] (L → F2)))
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2)]
  rw [Module.finrank_linearMap F2 F2, U.finrank_quotient]
  simp [F2]

/-- The whole parity-check ensemble has the expected matrix cardinality. -/
theorem card_parityChecks :
    Nat.card ((K → F2) →ₗ[F2] (L → F2)) =
      2 ^ (Fintype.card K * Fintype.card L) := by
  classical
  letI : Finite ((K → F2) →ₗ[F2] (L → F2)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI := Fintype.ofFinite ((K → F2) →ₗ[F2] (L → F2))
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2),
    Module.finrank_linearMap F2 F2]
  simp [F2]

/-- Exact fixed-subspace containment probability for an unconditioned parity map. -/
theorem annihilating_fraction (U : Submodule F2 (K → F2)) :
    (Nat.card {f : (K → F2) →ₗ[F2] (L → F2) // U ≤ LinearMap.ker f} : ℚ) /
      Nat.card ((K → F2) →ₗ[F2] (L → F2)) =
        1 / (2 : ℚ) ^ (Module.finrank F2 U * Fintype.card L) := by
  rw [card_annihilating, card_parityChecks]
  push_cast
  have hd : Module.finrank F2 U ≤ Fintype.card K := by
    simpa using U.finrank_le
  have he : Fintype.card K * Fintype.card L =
      (Fintype.card K - Module.finrank F2 U) * Fintype.card L +
        Module.finrank F2 U * Fintype.card L := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hd]
  rw [he, pow_add]
  field_simp

/-- Every large-dimensional subspace contains a subspace of the prescribed dimension. -/
theorem exists_subspace_dim (V : Submodule F2 (K → F2)) (k : ℕ)
    (hk : k ≤ Module.finrank F2 V) :
    ∃ W : Submodule F2 (K → F2), W ≤ V ∧ Module.finrank F2 W = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := F2) hk
  let W := Submodule.span F2 (Set.range (fun i : Fin k => (v i).val))
  refine ⟨W, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (v i).property
  · have hi := hv.map' V.subtype V.ker_subtype
    change Module.finrank F2 (Submodule.span F2 (Set.range (fun i : Fin k => (v i).val))) = k
    exact (finrank_span_eq_card hi).trans (Fintype.card_fin k)

/-- Fixed-dimensional subspaces inside an actual binary subspace. -/
noncomputable def subspacesWithin (V : Submodule F2 (K → F2)) (k : ℕ) :
    Finset (Submodule F2 (K → F2)) := by
  classical
  letI := Fintype.ofFinite (Submodule F2 (K → F2))
  exact Finset.univ.filter (fun W => W ≤ V ∧ Module.finrank F2 W = k)

/-- Parity-check maps annihilating a specified subspace. -/
noncomputable def annihilatingMaps (W : Submodule F2 (K → F2)) :
    Finset ((K → F2) →ₗ[F2] (L → F2)) := by
  classical
  letI : Finite ((K → F2) →ₗ[F2] (L → F2)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI := Fintype.ofFinite ((K → F2) →ₗ[F2] (L → F2))
  exact Finset.univ.filter (fun f => W ≤ LinearMap.ker f)

/-- The bad intersection event, in the unconditioned parity-check ensemble. -/
noncomputable def intersectionBad (V : Submodule F2 (K → F2)) (k : ℕ) :
    Finset ((K → F2) →ₗ[F2] (L → F2)) := by
  classical
  letI : Finite ((K → F2) →ₗ[F2] (L → F2)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI := Fintype.ofFinite ((K → F2) →ₗ[F2] (L → F2))
  exact Finset.univ.filter (fun f => k ≤ Module.finrank F2 (V ⊓ LinearMap.ker f : Submodule F2 (K → F2)))

/-- An intersection event is covered by containment events for small subspaces. -/
theorem intersectionBad_subset (V : Submodule F2 (K → F2)) (k : ℕ) :
    intersectionBad (L := L) V k ⊆
      (subspacesWithin V k).biUnion (fun W => annihilatingMaps (L := L) W) := by
  classical
  intro f hf
  have hf' : k ≤ Module.finrank F2 (V ⊓ LinearMap.ker f : Submodule F2 (K → F2)) := by
    simpa [intersectionBad] using hf
  obtain ⟨W, hW, hd⟩ := exists_subspace_dim (V ⊓ LinearMap.ker f) k hf'
  apply Finset.mem_biUnion.mpr
  refine ⟨W, ?_, ?_⟩
  · simpa [subspacesWithin] using (show W ≤ V ∧ Module.finrank F2 W = k from
      ⟨hW.trans inf_le_left, hd⟩)
  · simpa [annihilatingMaps] using hW.trans inf_le_right

/-- Finite union bound before the Grassmannian cardinal estimate is inserted. -/
theorem intersectionBad_card_le (V : Submodule F2 (K → F2)) (k : ℕ) :
    (intersectionBad (L := L) V k).card ≤
      (subspacesWithin V k).card * 2 ^ ((Fintype.card K - k) * Fintype.card L) := by
  classical
  apply (Finset.card_le_card (intersectionBad_subset V k)).trans
  apply Finset.card_biUnion_le_card_mul
  intro W hW
  have hd : Module.finrank F2 W = k := by
    exact (show W ≤ V ∧ Module.finrank F2 W = k by simpa [subspacesWithin] using hW).2
  have he : (annihilatingMaps (L := L) W).card =
      Nat.card {f : (K → F2) →ₗ[F2] (L → F2) // W ≤ LinearMap.ker f} := by
    rw [← Fintype.card_coe (annihilatingMaps (L := L) W),
      ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun f => by simp [annihilatingMaps])
  rw [he, card_annihilating, hd]

end ParityChecks
end FractionalDimension.GKLocalExistence
