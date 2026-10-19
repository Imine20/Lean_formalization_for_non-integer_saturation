import FractionalDimension.SameFamilyMain

/-! Incidence counting for the SAME complete generator-value witness.
Only injectivity of this chosen witness is used. No restriction is imposed on
arbitrary connected presentations in the definition of the intrinsic minimum.
The zero-qubit case is retained in the additive estimate. -/
namespace FractionalDimension.FullRangeGeneratorCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {C : BinaryStabilizer n}

/-- Every nonzero Pauli has an actual active qubit, including mixed Paulis. -/
theorem exists_active (P : GeneratingPresentation C) (j : Fin P.generatorCount)
    (hj : P.generator j ≠ 0) : ∃ q, j ∈ DistinctParticipation.activeIndices P q := by
  by_contra h
  apply hj
  have hz (q : Fin n) : (P.generator j).1 q = 0 ∧ (P.generator j).2 q = 0 := by
    have hn : ¬nonidentityAt (P.generator j) q := by
      intro hq
      exact h ⟨q,by simpa [DistinctParticipation.activeIndices] using hq⟩
    simpa [nonidentityAt] using hn
  exact Prod.ext (funext (fun q => (hz q).1)) (funext (fun q => (hz q).2))

/-- An injective chosen value-list contains at most one identity, and every
other row can be charged to one actual qubit incidence. Works for n=0. -/
theorem generatorCount_le_incidence_add_one (P : GeneratingPresentation C)
    (hi : Function.Injective P.generator) :
    P.generatorCount ≤ (∑ q : Fin n, DistinctParticipation.participation P q) + 1 := by
  let Z := {j : Fin P.generatorCount // P.generator j = 0}
  let A := Σ q : Fin n, {j : Fin P.generatorCount //
    j ∈ DistinctParticipation.activeIndices P q}
  let f : Fin P.generatorCount → Z ⊕ A := fun j =>
    if hj : P.generator j = 0 then Sum.inl ⟨j,hj⟩
    else Sum.inr ⟨(exists_active P j hj).choose,
      ⟨j,(exists_active P j hj).choose_spec⟩⟩
  let g : Z ⊕ A → Fin P.generatorCount :=
    Sum.elim Subtype.val (fun x => x.2.val)
  have hgf : Function.LeftInverse g f := by
    intro j
    dsimp [f]
    split_ifs <;> rfl
  have hf : Function.Injective f := hgf.injective
  have hz : Fintype.card Z ≤ 1 := Fintype.card_le_one_iff.mpr (by
    intro i j
    exact Subtype.ext (hi (i.property.trans j.property.symm)))
  have hc : P.generatorCount ≤ Fintype.card Z +
      ∑ q : Fin n, DistinctParticipation.participation P q := by
    simpa [A,DistinctParticipation.participation] using Fintype.card_le_of_injective f hf
  omega

/-- A bounded-participation chosen witness has a linear number of distinct
values up to the possible identity. No bounded row weight is needed. -/
theorem generatorCount_le_mul_add_one (P : GeneratingPresentation C)
    (hi : Function.Injective P.generator) (K : ℕ)
    (hk : ∀ q, DistinctParticipation.participation P q ≤ K) :
    P.generatorCount ≤ n*K+1 := by
  have hs : (∑ q : Fin n, DistinctParticipation.participation P q) ≤ n*K := by
    calc
      _ ≤ ∑ _q : Fin n, K := Finset.sum_le_sum (fun q _ => hk q)
      _ = n*K := by simp
  exact (generatorCount_le_incidence_add_one P hi).trans (Nat.add_le_add_right hs 1)

/-- For positive actual qubit count the additive identity term is absorbed. -/
theorem generatorCount_le_linear (P : GeneratingPresentation C)
    (hi : Function.Injective P.generator) (K : ℕ)
    (hk : ∀ q, DistinctParticipation.participation P q ≤ K) (hn : 0 < n) :
    P.generatorCount ≤ n*(K+1) := by
  have h := generatorCount_le_mul_add_one P hi K hk
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Upgrade the very SAME full-value-range witness, retaining graph equality,
weight and participation while adding explicit generator-count bounds. -/
theorem full_range_with_generator_count {C : StabilizerFamily}
    {P : PresentationFamily C} (h : SameFamilyMain.FullValueRangeWitness C P) :
    ∃ Q : (m : ℕ) → GeneratingPresentation (C.code m),
      (∀ m, Set.range (Q m).generator = Set.range (P m).presentation.generator) ∧
      (∀ m, (Q m).graph = (P m).presentation.graph) ∧
      (∀ m, Function.Injective (Q m).generator) ∧
      (∃ H : ℝ, 0 < H ∧ ∀ m (j : Fin (Q m).generatorCount),
        (pauliWeight ((Q m).generator j) : ℝ) ≤ H) ∧
      ∃ K : ℕ, 0 < K ∧
        (∀ m (q : Fin (C.n m)), DistinctParticipation.participation (Q m) q ≤ K) ∧
        (∀ m, (Q m).generatorCount ≤ C.n m*K+1) ∧
        (∀ m, 0 < C.n m → (Q m).generatorCount ≤ C.n m*(K+1)) := by
  obtain ⟨Q,hr,hg,hi,hw,K,hK,hp⟩ := h
  exact ⟨Q,hr,hg,hi,hw,K,hK,hp,
    fun m => generatorCount_le_mul_add_one (Q m) (hi m) K (hp m),
    fun m hn => generatorCount_le_linear (Q m) (hi m) K (hp m) hn⟩

end
end FractionalDimension.FullRangeGeneratorCount