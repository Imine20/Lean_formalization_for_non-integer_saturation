import FractionalDimension.IndexedPresentations
import FractionalDimension.CompletedExternalInputs

/-!
# Minimum intrinsic dimension over arbitrary index cardinalities

The infimum agrees with the existing finite-value presentation infimum.
Infinite repetition, nonlocal/high-weight Paulis and redundant mixed rows
remain allowed. Compression preserves the exact graph at every block.
-/

namespace FractionalDimension
universe u

/-- Full generating lists may have arbitrary index cardinality in any universe. -/
structure IndexedPresentationFamily (C : StabilizerFamily) where
  index : ℕ → Type u
  generator : (m : ℕ) → index m → Pauli (C.n m)
  span_eq : ∀ m, Submodule.span F2 (Set.range (generator m)) = (C.code m).stabilizer
  connected : ∀ m, (indexedGeneratorGraph (generator m)).Connected

namespace IndexedPresentationFamily

variable {C : StabilizerFamily}

def graphs (P : IndexedPresentationFamily C) (m : ℕ) : SimpleGraph (Fin (C.n m)) :=
  indexedGeneratorGraph (P.generator m)

noncomputable def toPresentationFamily (P : IndexedPresentationFamily C) :
    PresentationFamily C := fun m =>
  GeneratingPresentation.admissibleOfIndexed (P.generator m) (P.span_eq m) (P.connected m)

@[simp] theorem compressed_graphs_eq (P : IndexedPresentationFamily C) :
    presentationGraphs P.toPresentationFamily = P.graphs := by
  funext m
  exact GeneratingPresentation.admissibleOfIndexed_graph _ _ _

/-- Lift a finite indexed family into the same arbitrary universe. -/
noncomputable def ofPresentationFamily (P : PresentationFamily C) :
    IndexedPresentationFamily.{u} C where
  index m := ULift.{u} (Fin (P m).presentation.generatorCount)
  generator m j := (P m).presentation.generator j.down
  span_eq m := by
    convert (P m).presentation.span_eq using 1
    congr 1
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.down, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i⟩, rfl⟩
  connected m := by
    have heq : indexedGeneratorGraph
        (fun j : ULift.{u} (Fin (P m).presentation.generatorCount) =>
          (P m).presentation.generator j.down) = (P m).graph := by
      ext q r
      change (q ≠ r ∧ ∃ i : ULift.{u} (Fin (P m).presentation.generatorCount),
        nonidentityAt ((P m).presentation.generator i.down) q ∧
        nonidentityAt ((P m).presentation.generator i.down) r) ↔
        q ≠ r ∧ ∃ i, nonidentityAt ((P m).presentation.generator i) q ∧
          nonidentityAt ((P m).presentation.generator i) r
      constructor
      · rintro ⟨hne, i, hq, hr⟩
        exact ⟨hne, i.down, hq, hr⟩
      · rintro ⟨hne, i, hq, hr⟩
        exact ⟨hne, ⟨i⟩, hq, hr⟩
    rw [heq]
    exact (P m).connected

@[simp] theorem lifted_graphs_eq (P : PresentationFamily C) :
    (ofPresentationFamily.{u} P).graphs = presentationGraphs P := by
  funext m
  ext q r
  change (q ≠ r ∧ ∃ i : ULift.{u} (Fin (P m).presentation.generatorCount),
    nonidentityAt ((P m).presentation.generator i.down) q ∧
    nonidentityAt ((P m).presentation.generator i.down) r) ↔
    q ≠ r ∧ ∃ i, nonidentityAt ((P m).presentation.generator i) q ∧
      nonidentityAt ((P m).presentation.generator i) r
  constructor
  · rintro ⟨hne, i, hq, hr⟩
    exact ⟨hne, i.down, hq, hr⟩
  · rintro ⟨hne, i, hq, hr⟩
    exact ⟨hne, ⟨i⟩, hq, hr⟩

end IndexedPresentationFamily

/-- Infimum over all connected lists with ANY index cardinality. -/
noncomputable def minimumIndexedIntrinsicDimension (C : StabilizerFamily) : EReal :=
  ⨅ P : IndexedPresentationFamily.{u} C, AssouadDim C.n P.graphs

/-- Exact equality of infima, with no finiteness assumption on indexed lists. -/
theorem minimumIndexedIntrinsicDimension_eq_finite (C : StabilizerFamily) :
    minimumIndexedIntrinsicDimension.{u} C = minimumIntrinsicDimension C := by
  apply le_antisymm
  · apply le_iInf
    intro P
    have h := iInf_le (fun Q : IndexedPresentationFamily.{u} C =>
      AssouadDim C.n Q.graphs) (IndexedPresentationFamily.ofPresentationFamily.{u} P)
    simpa only [minimumIndexedIntrinsicDimension, IndexedPresentationFamily.lifted_graphs_eq] using h
  · apply le_iInf
    intro P
    have h := iInf_le (fun Q : PresentationFamily C =>
      AssouadDim C.n (presentationGraphs Q)) P.toPresentationFamily
    simpa only [minimumIntrinsicDimension, IndexedPresentationFamily.compressed_graphs_eq] using h

/-- Every arbitrary indexed representation obeys the same dimension lower bound. -/
theorem all_indexed_presentations_dimension_lower {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta) (P : IndexedPresentationFamily.{u} C) :
    (beta : EReal) ≤ AssouadDim C.n P.graphs := by
  simpa only [IndexedPresentationFamily.compressed_graphs_eq] using
    all_presentations_dimension_lower externalInputs_proved construction P.toPresentationFamily

/-- The core equality even when infinitely repeated generating lists are admitted. -/
theorem minimumIndexedIntrinsicDimension_eq {C : StabilizerFamily} {beta : ℝ}
    (construction : ConstructionInputs C beta) :
    minimumIndexedIntrinsicDimension.{u} C = (beta : EReal) := by
  rw [minimumIndexedIntrinsicDimension_eq_finite]
  exact minimumIntrinsicDimension_eq_without_external_inputs construction

end FractionalDimension

#print axioms FractionalDimension.IndexedPresentationFamily.compressed_graphs_eq
#print axioms FractionalDimension.minimumIndexedIntrinsicDimension_eq_finite
#print axioms FractionalDimension.all_indexed_presentations_dimension_lower
#print axioms FractionalDimension.minimumIndexedIntrinsicDimension_eq