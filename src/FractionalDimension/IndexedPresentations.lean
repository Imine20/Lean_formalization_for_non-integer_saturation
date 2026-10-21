import FractionalDimension.Stabilizer

/-!
# Arbitrary indexed stabilizer generators, including infinite lists

Only the finite set of Pauli VALUES matters. Compression preserves the entire
span and EXACT common-support graph, not merely a spanning subgraph. No bound
on index cardinality, Pauli weight, participation, or redundancy is assumed.
-/

namespace FractionalDimension

/-- Common-support interaction graph for any index type. -/
def indexedGeneratorGraph {n : ℕ} {ι : Type*} (g : ι → Pauli n) :
    SimpleGraph (Fin n) where
  Adj q r := q ≠ r ∧ ∃ i : ι, nonidentityAt (g i) q ∧ nonidentityAt (g i) r
  symm := by
    constructor
    rintro q r ⟨hne, i, hq, hr⟩
    exact ⟨hne.symm, i, hr, hq⟩
  loopless := by
    constructor
    intro q h
    exact h.1 rfl

namespace GeneratingPresentation

variable {n : ℕ} {C : BinaryStabilizer n}

/-- Replace an arbitrary (possibly infinite) list by all its distinct values.
The index type need not be finite, countable, or decidable. -/
noncomputable def ofIndexed {ι : Type*} (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer) :
    GeneratingPresentation C := by
  classical
  letI : Fintype (Set.range g) := Fintype.ofFinite _
  exact ofFinite (fun p : Set.range g => p.val) (by
    convert hg using 1
    congr 1
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property
    · intro hp
      exact ⟨⟨p, hp⟩, rfl⟩)

/-- Compression preserves exactly the Pauli value set. -/
theorem ofIndexed_range {ι : Type*} (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer) :
    Set.range (ofIndexed g hg).generator = Set.range g := by
  classical
  letI : Fintype (Set.range g) := Fintype.ofFinite _
  change Set.range (fun j : Fin (Fintype.card (Set.range g)) =>
    ((Fintype.equivFin (Set.range g)).symm j).val) = Set.range g
  ext p
  constructor
  · rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin (Set.range g)).symm j).property
  · intro hp
    refine ⟨Fintype.equivFin (Set.range g) ⟨p, hp⟩, ?_⟩
    simp

/-- Exact graph equality, including every edge from high-weight/nonlocal rows. -/
theorem ofIndexed_graph_eq {ι : Type*} (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer) :
    (ofIndexed g hg).graph = indexedGeneratorGraph g := by
  ext q r
  change (q ≠ r ∧ ∃ j, nonidentityAt ((ofIndexed g hg).generator j) q ∧
    nonidentityAt ((ofIndexed g hg).generator j) r) ↔
    q ≠ r ∧ ∃ i, nonidentityAt (g i) q ∧ nonidentityAt (g i) r
  constructor
  · rintro ⟨hne, j, hq, hr⟩
    have hp : (ofIndexed g hg).generator j ∈ Set.range g := by
      rw [← ofIndexed_range g hg]
      exact Set.mem_range_self j
    obtain ⟨i, hi⟩ := hp
    exact ⟨hne, i, hi ▸ hq, hi ▸ hr⟩
  · rintro ⟨hne, i, hq, hr⟩
    have hp : g i ∈ Set.range (ofIndexed g hg).generator := by
      rw [ofIndexed_range g hg]
      exact Set.mem_range_self i
    obtain ⟨j, hj⟩ := hp
    exact ⟨hne, j, hj ▸ hq, hj ▸ hr⟩

/-- Any connected arbitrary indexed family yields an admissible presentation
with exactly the same graph. -/
noncomputable def admissibleOfIndexed {ι : Type*} (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer)
    (hc : (indexedGeneratorGraph g).Connected) : AdmissiblePresentation C where
  presentation := ofIndexed g hg
  connected := by simpa only [ofIndexed_graph_eq] using hc

@[simp] theorem admissibleOfIndexed_graph {ι : Type*} (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer)
    (hc : (indexedGeneratorGraph g).Connected) :
    (admissibleOfIndexed g hg hc).graph = indexedGeneratorGraph g :=
  ofIndexed_graph_eq g hg

end GeneratingPresentation
end FractionalDimension

#print axioms FractionalDimension.GeneratingPresentation.ofIndexed
#print axioms FractionalDimension.GeneratingPresentation.ofIndexed_range
#print axioms FractionalDimension.GeneratingPresentation.ofIndexed_graph_eq
#print axioms FractionalDimension.GeneratingPresentation.admissibleOfIndexed_graph