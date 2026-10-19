import FractionalDimension.Stabilizer

/-!
# Transport and elementary changes of arbitrary generating presentations

These lemmas concern the actual common-support graph of the named rows.
Equal spans alone are deliberately not used to identify presentation graphs.
Logical operators and ordinary distance belong to the stabilizer subspace.
-/

namespace FractionalDimension

namespace BinaryStabilizer

variable {n : ℕ}

/-- The logical sector depends on the stabilizer subspace, not a generating list. -/
theorem logical_iff_of_stabilizer_eq (C D : BinaryStabilizer n)
    (h : C.stabilizer = D.stabilizer) (p : Pauli n) :
    C.Logical p ↔ D.Logical p := by
  simp only [Logical, h]

/-- A change of generating presentation cannot change the ordinary distance bound. -/
theorem distanceAtLeast_iff_of_stabilizer_eq (C D : BinaryStabilizer n)
    (h : C.stabilizer = D.stabilizer) (d : ℕ) :
    C.DistanceAtLeast d ↔ D.DistanceAtLeast d := by
  simp only [DistanceAtLeast, logical_iff_of_stabilizer_eq C D h]

end BinaryStabilizer

namespace GeneratingPresentation

variable {n : ℕ} {C : BinaryStabilizer n}

/-- Inclusion of the actual row sets implies inclusion of actual graph edges. -/
theorem graph_le_of_range_subset (P Q : GeneratingPresentation C)
    (h : Set.range P.generator ⊆ Set.range Q.generator) :
    P.graph ≤ Q.graph := by
  intro q r hp
  rcases hp with ⟨hne, j, hq, hr⟩
  obtain ⟨k, hk⟩ := h ⟨j, rfl⟩
  exact ⟨hne, k, hk.symm ▸ hq, hk.symm ▸ hr⟩

/-- Identical row sets give identical common-support graphs, including redundant rows. -/
theorem graph_eq_of_range_eq (P Q : GeneratingPresentation C)
    (h : Set.range P.generator = Set.range Q.generator) :
    P.graph = Q.graph := by
  apply le_antisymm
  · exact graph_le_of_range_subset P Q h.subset
  · exact graph_le_of_range_subset Q P h.symm.subset

/-- Add one already-stabilizer row; its membership proves the full span is retained. -/
noncomputable def appendRow (P : GeneratingPresentation C) (p : Pauli n)
    (hp : p ∈ C.stabilizer) : GeneratingPresentation C :=
  ofFinite (fun j : Sum (Fin P.generatorCount) Unit =>
    match j with
    | Sum.inl i => P.generator i
    | Sum.inr _ => p) (by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨j, rfl⟩
        cases j with
        | inl i => exact P.generator_mem i
        | inr u => exact hp
      · rw [← P.span_eq]
        apply Submodule.span_mono
        rintro x ⟨j, rfl⟩
        exact ⟨Sum.inl j, rfl⟩)

/-- The only new edges from appending a row join two sites in that row's support. -/
theorem appendRow_graph_adj_iff (P : GeneratingPresentation C) (p : Pauli n)
    (hp : p ∈ C.stabilizer) (q r : Fin n) :
    (appendRow P p hp).graph.Adj q r ↔
      P.graph.Adj q r ∨
        (q ≠ r ∧ nonidentityAt p q ∧ nonidentityAt p r) := by
  unfold appendRow
  rw [ofFinite_graph_adj_iff]
  constructor
  · rintro ⟨hne, j, hq, hr⟩
    cases j with
    | inl i => exact Or.inl ⟨hne, i, hq, hr⟩
    | inr u => exact Or.inr ⟨hne, hq, hr⟩
  · rintro (h | h)
    · rcases h with ⟨hne, j, hq, hr⟩
      exact ⟨hne, Sum.inl j, hq, hr⟩
    · rcases h with ⟨hne, hq, hr⟩
      exact ⟨hne, Sum.inr (), hq, hr⟩

/-- Appending the identity Pauli does not change the actual graph. -/
theorem appendZero_graph (P : GeneratingPresentation C) :
    (appendRow P 0 C.stabilizer.zero_mem).graph = P.graph := by
  ext q r
  rw [appendRow_graph_adj_iff]
  simp [nonidentityAt]

/-- Repeating a named generator does not change the actual graph. -/
theorem appendDuplicate_graph (P : GeneratingPresentation C) (j : Fin P.generatorCount) :
    (appendRow P (P.generator j) (P.generator_mem j)).graph = P.graph := by
  ext q r
  rw [appendRow_graph_adj_iff]
  constructor
  · rintro (h | ⟨hne, hq, hr⟩)
    · exact h
    · exact ⟨hne, j, hq, hr⟩
  · exact Or.inl

/-- More generally, appending a row supported inside one old row preserves the graph. -/
theorem appendRow_graph_of_support_subset (P : GeneratingPresentation C)
    (p : Pauli n) (hp : p ∈ C.stabilizer) (j : Fin P.generatorCount)
    (hs : ∀ q, nonidentityAt p q → nonidentityAt (P.generator j) q) :
    (appendRow P p hp).graph = P.graph := by
  ext q r
  rw [appendRow_graph_adj_iff]
  constructor
  · rintro (h | ⟨hne, hq, hr⟩)
    · exact h
    · exact ⟨hne, j, hs q hq, hs r hr⟩
  · exact Or.inl

end GeneratingPresentation

end FractionalDimension
