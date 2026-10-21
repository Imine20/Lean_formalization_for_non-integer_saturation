import FractionalDimension.PresentationTransport
import FractionalDimension.CliqueBlowup
import Mathlib.Tactic

/-! The manuscript's actual ordered nonzero pair-XOR star completion. -/
namespace FractionalDimension

theorem nonidentityAt_add_subset {n : ℕ} (p s : Pauli n) (q : Fin n)
    (h : nonidentityAt (p+s) q) : nonidentityAt p q ∨ nonidentityAt s q := by
  by_cases hp : nonidentityAt p q
  · exact Or.inl hp
  by_cases hs : nonidentityAt s q
  · exact Or.inr hs
  have hp0 : p.1 q=0 ∧ p.2 q=0 := by simpa [nonidentityAt] using hp
  have hs0 : s.1 q=0 ∧ s.2 q=0 := by simpa [nonidentityAt] using hs
  simp [nonidentityAt,hp0.1,hp0.2,hs0.1,hs0.2] at h

theorem nonidentityAt_add_iff_of_not_right {n : ℕ} (p s : Pauli n) (q : Fin n)
    (h : ¬nonidentityAt s q) : nonidentityAt (p+s) q ↔ nonidentityAt p q := by
  have hs0 : s.1 q=0 ∧ s.2 q=0 := by simpa [nonidentityAt] using h
  simp [nonidentityAt,hs0.1,hs0.2]

namespace GeneratingPresentation
variable {n : ℕ} {C : BinaryStabilizer n} {V : Type*}

abbrev StarPair (P : GeneratingPresentation C) (center : Fin P.generatorCount→V) :=
  {ij : Fin P.generatorCount × Fin P.generatorCount //
    center ij.1=center ij.2 ∧ ij.1 < ij.2 ∧ P.generator ij.1+P.generator ij.2≠0}

noncomputable def starGenerator (P : GeneratingPresentation C) (center : Fin P.generatorCount→V) :
    Sum (Fin P.generatorCount) (StarPair P center) → Pauli n
  | .inl i => P.generator i
  | .inr ij => P.generator ij.val.1+P.generator ij.val.2

/-- Every original row is retained; every unordered nonzero pair at its actual
common center is appended once. No zero product or reversed duplicate is added. -/
noncomputable def starCompletion (P : GeneratingPresentation C) (center : Fin P.generatorCount→V) :
    GeneratingPresentation C := by
  classical
  apply ofFinite (starGenerator P center)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨j,rfl⟩
    cases j with
    | inl i => exact P.generator_mem i
    | inr ij => exact C.stabilizer.add_mem (P.generator_mem ij.val.1) (P.generator_mem ij.val.2)
  · rw [←P.span_eq]
    apply Submodule.span_mono
    rintro p ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩

/-- Exact actual common-support adjacency after star completion, including
cancellation. Each original center-support union becomes a clique. -/
theorem starCompletion_graph_adj_iff (P : GeneratingPresentation C)
    (center : Fin P.generatorCount→V) (q r : Fin n) :
    (P.starCompletion center).graph.Adj q r ↔ q≠r ∧
      ∃ i j, center i=center j ∧ nonidentityAt (P.generator i) q ∧ nonidentityAt (P.generator j) r := by
  classical
  unfold starCompletion
  rw [ofFinite_graph_adj_iff]
  constructor
  · rintro ⟨hne,k,hq,hr⟩
    refine ⟨hne,?_⟩
    cases k with
    | inl i => exact ⟨i,i,rfl,hq,hr⟩
    | inr ij =>
      rcases nonidentityAt_add_subset _ _ q hq with hqi | hqj <;>
        rcases nonidentityAt_add_subset _ _ r hr with hri | hrj
      · exact ⟨ij.val.1,ij.val.1,rfl,hqi,hri⟩
      · exact ⟨ij.val.1,ij.val.2,ij.property.1,hqi,hrj⟩
      · exact ⟨ij.val.2,ij.val.1,ij.property.1.symm,hqj,hri⟩
      · exact ⟨ij.val.2,ij.val.2,rfl,hqj,hrj⟩
  · rintro ⟨hne,i,j,hcenter,hqi,hrj⟩
    refine ⟨hne,?_⟩
    by_cases hri : nonidentityAt (P.generator i) r
    · exact ⟨Sum.inl i,hqi,hri⟩
    by_cases hqj : nonidentityAt (P.generator j) q
    · exact ⟨Sum.inl j,hqj,hrj⟩
    have hij : i≠j := by
      intro heq
      subst j
      exact hri hrj
    have hsq : nonidentityAt (P.generator i+P.generator j) q :=
      (nonidentityAt_add_iff_of_not_right _ _ q hqj).mpr hqi
    have hsr : nonidentityAt (P.generator i+P.generator j) r := by
      rw [add_comm]
      exact (nonidentityAt_add_iff_of_not_right _ _ r hri).mpr hrj
    have hsum : P.generator i+P.generator j≠0 := by
      intro heq
      rw [heq] at hsq
      simp [nonidentityAt] at hsq
    by_cases hlt : i < j
    · exact ⟨Sum.inr ⟨(i,j),hcenter,hlt,hsum⟩,hsq,hsr⟩
    · have hjlt : j < i := by omega
      have hsum' : P.generator j+P.generator i≠0 := by simpa only [add_comm] using hsum
      refine ⟨Sum.inr ⟨(j,i),hcenter.symm,hjlt,hsum'⟩,?_,?_⟩
      · simpa only [starGenerator,add_comm] using hsq
      · simpa only [starGenerator,add_comm] using hsr

/-- The actual cell-intersection graph, before any qubits replace cells. -/
def intersectionGraph {W : Type*} (Inc : W→V→Prop) : SimpleGraph W where
  Adj c d := c≠d ∧ ∃ v, Inc c v ∧ Inc d v
  symm := by
    constructor
    rintro c d ⟨hne,v,hc,hd⟩
    exact ⟨hne.symm,v,hd,hc⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

/-- Exact star completion follows from local support placement and actual
incident-check coverage at each corner. Neither graph equality nor clique
completion is assumed. -/
theorem starCompletion_graph_eq_cliqueBlowup {W : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount→V)
    (π : Fin n→W) (Inc : W→V→Prop)
    (hInc : ∀ c, ∃ v, Inc c v)
    (hsupport : ∀ i q, nonidentityAt (P.generator i) q → Inc (π q) (center i))
    (hcorner : ∀ q v, Inc (π q) v →
      ∃ i, center i=v ∧ nonidentityAt (P.generator i) q) :
    (P.starCompletion center).graph = MetricTransport.cliqueBlowup (intersectionGraph Inc) π := by
  ext q r
  rw [starCompletion_graph_adj_iff]
  change (q≠r ∧ ∃ i j, center i=center j ∧ nonidentityAt (P.generator i) q ∧
      nonidentityAt (P.generator j) r) ↔
    q≠r ∧ (π q=π r ∨ (π q≠π r ∧ ∃ v, Inc (π q) v ∧ Inc (π r) v))
  constructor
  · rintro ⟨hne,i,j,hij,hq,hr⟩
    refine ⟨hne,?_⟩
    by_cases heq : π q=π r
    · exact Or.inl heq
    · exact Or.inr ⟨heq,center i,hsupport i q hq,hij ▸ hsupport j r hr⟩
  · rintro ⟨hne,h⟩
    have hshared : ∃ v, Inc (π q) v ∧ Inc (π r) v := by
      rcases h with heq | hdiff
      · obtain ⟨v,hv⟩ := hInc (π q)
        exact ⟨v,hv,heq ▸ hv⟩
      · exact hdiff.2
    obtain ⟨v,hq,hr⟩ := hshared
    obtain ⟨i,hi,hqi⟩ := hcorner q v hq
    obtain ⟨j,hj,hrj⟩ := hcorner r v hr
    exact ⟨hne,i,j,hi.trans hj.symm,hqi,hrj⟩

end GeneratingPresentation
end FractionalDimension