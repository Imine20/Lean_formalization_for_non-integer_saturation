import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Binary stabilizers and arbitrary connected generating presentations

Paulis are represented modulo phase by their binary X and Z coordinate vectors.
The generator count is unrestricted; generators may repeat, be redundant, be
the identity, or have both X and Z coordinates. No weight or participation
bound appears in the presentation type. Finite index sets are represented by
Fin generatorCount; GeneratingPresentation.ofFinite proves that an arbitrary
finite indexed family can be reindexed into this representation.
-/

namespace FractionalDimension

abbrev F2 := ZMod 2

/-- An ordinary binary Pauli operator, modulo its scalar phase. -/
abbrev Pauli (n : ℕ) := (Fin n → F2) × (Fin n → F2)

/-- The standard binary symplectic commutation pairing. -/
def symplectic {n : ℕ} (p q : Pauli n) : F2 :=
  ∑ i : Fin n, (p.1 i * q.2 i - p.2 i * q.1 i)

@[simp] theorem symplectic_self {n : ℕ} (p : Pauli n) :
    symplectic p p = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [mul_comm]

/-- Whether a Pauli acts nontrivially on a physical qubit. -/
def nonidentityAt {n : ℕ} (p : Pauli n) (i : Fin n) : Prop :=
  p.1 i ≠ 0 ∨ p.2 i ≠ 0

/-- Ordinary Pauli weight; a Y at a site counts once. -/
noncomputable def pauliWeight {n : ℕ} (p : Pauli n) : ℕ := by
  classical
  exact (Finset.univ.filter (nonidentityAt p)).card

/-- An isotropic binary symplectic submodule specifying a stabilizer code. -/
structure BinaryStabilizer (n : ℕ) where
  stabilizer : Submodule F2 (Pauli n)
  isotropic : ∀ p ∈ stabilizer, ∀ q ∈ stabilizer, symplectic p q = 0

/-- A nontrivial logical Pauli: in the centralizer but outside the stabilizer. -/
def BinaryStabilizer.Logical {n : ℕ} (C : BinaryStabilizer n) (p : Pauli n) : Prop :=
  (∀ s ∈ C.stabilizer, symplectic p s = 0) ∧ p ∉ C.stabilizer

/-- Nonvacuity of the logical sector, corresponding to at least one encoded qubit. -/
def BinaryStabilizer.HasLogical {n : ℕ} (C : BinaryStabilizer n) : Prop :=
  ∃ p : Pauli n, C.Logical p

/-- A lower bound for ordinary Pauli distance, with no presentation dependence. -/
def BinaryStabilizer.DistanceAtLeast {n : ℕ} (C : BinaryStabilizer n) (d : ℕ) : Prop :=
  ∀ p : Pauli n, C.Logical p → d ≤ pauliWeight p

/-- An arbitrary finite generating family for the entire fixed stabilizer. -/
structure GeneratingPresentation {n : ℕ} (C : BinaryStabilizer n) where
  generatorCount : ℕ
  generator : Fin generatorCount → Pauli n
  span_eq : Submodule.span F2 (Set.range generator) = C.stabilizer

namespace GeneratingPresentation

variable {n : ℕ} {C : BinaryStabilizer n}

theorem generator_mem (P : GeneratingPresentation C) (j : Fin P.generatorCount) :
    P.generator j ∈ C.stabilizer := by
  rw [← P.span_eq]
  exact Submodule.subset_span ⟨j, rfl⟩

theorem generators_commute (P : GeneratingPresentation C)
    (i j : Fin P.generatorCount) :
    symplectic (P.generator i) (P.generator j) = 0 :=
  C.isotropic _ (P.generator_mem i) _ (P.generator_mem j)

/-- The actual unit-edge check graph: common support of one named generator. -/
def graph (P : GeneratingPresentation C) : SimpleGraph (Fin n) where
  Adj q r := q ≠ r ∧
    ∃ j : Fin P.generatorCount, nonidentityAt (P.generator j) q ∧
      nonidentityAt (P.generator j) r
  symm := by
    constructor
    intro q r h
    rcases h with ⟨hne, j, hq, hr⟩
    exact ⟨hne.symm, j, hr, hq⟩
  loopless := by
    constructor
    intro q h
    exact h.1 rfl

@[simp] theorem graph_adj_iff (P : GeneratingPresentation C) (q r : Fin n) :
    P.graph.Adj q r ↔ q ≠ r ∧
      ∃ j : Fin P.generatorCount, nonidentityAt (P.generator j) q ∧
        nonidentityAt (P.generator j) r := Iff.rfl

/-- Any finite index type is allowed, including duplicates and redundant rows. -/
noncomputable def ofFinite {ι : Type*} [Fintype ι]
    (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer) :
    GeneratingPresentation C where
  generatorCount := Fintype.card ι
  generator := fun j => g ((Fintype.equivFin ι).symm j)
  span_eq := by
    convert hg using 1
    congr 1
    ext p
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(Fintype.equivFin ι).symm j, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fintype.equivFin ι i, by simp⟩

/-- Finite reindexing leaves precisely the common-support graph relation. -/
theorem ofFinite_graph_adj_iff {ι : Type*} [Fintype ι]
    (g : ι → Pauli n)
    (hg : Submodule.span F2 (Set.range g) = C.stabilizer)
    (q r : Fin n) :
    (ofFinite g hg).graph.Adj q r ↔
      q ≠ r ∧ ∃ i : ι, nonidentityAt (g i) q ∧ nonidentityAt (g i) r := by
  constructor
  · rintro ⟨hne, j, hq, hr⟩
    exact ⟨hne, (Fintype.equivFin ι).symm j, hq, hr⟩
  · rintro ⟨hne, i, hq, hr⟩
    refine ⟨hne, Fintype.equivFin ι i, ?_, ?_⟩
    · simpa [ofFinite] using hq
    · simpa [ofFinite] using hr

end GeneratingPresentation

/-- Exactly the connected presentations included in the intrinsic minimum. -/
structure AdmissiblePresentation {n : ℕ} (C : BinaryStabilizer n) where
  presentation : GeneratingPresentation C
  connected : presentation.graph.Connected

def AdmissiblePresentation.graph {n : ℕ} {C : BinaryStabilizer n}
    (P : AdmissiblePresentation C) : SimpleGraph (Fin n) :=
  P.presentation.graph

theorem AdmissiblePresentation.graph_connected {n : ℕ} {C : BinaryStabilizer n}
    (P : AdmissiblePresentation C) : P.graph.Connected :=
  P.connected

end FractionalDimension
