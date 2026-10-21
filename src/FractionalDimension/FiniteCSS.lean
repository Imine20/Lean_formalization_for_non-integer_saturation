import FractionalDimension.CSSMatrices

namespace FractionalDimension.FiniteCSS

variable {X Q Z : Type*} [Fintype X] [Fintype Q] [Fintype Z]

/-- Only labels are changed: every physical qubit and named row is retained. -/
noncomputable def onFin {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B F2) : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card B)) F2 :=
  fun i j => M ((Fintype.equivFin A).symm i) ((Fintype.equivFin B).symm j)

@[simp] theorem onFin_entry {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B F2) (i : A) (j : B) :
    onFin M (Fintype.equivFin A i) (Fintype.equivFin B j)=M i j := by
  simp [onFin]

/-- Reindexing performs the same exact finite matrix contraction. -/
theorem onFin_orthogonal (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) : onFin HX*(onFin HZ).transpose=0 := by
  ext x z
  change (∑ q : Fin (Fintype.card Q),
    HX ((Fintype.equivFin X).symm x) ((Fintype.equivFin Q).symm q)*
    HZ ((Fintype.equivFin Z).symm z) ((Fintype.equivFin Q).symm q))=0
  rw [(Fintype.equivFin Q).symm.sum_comp (fun t : Q =>
    HX ((Fintype.equivFin X).symm x) t * HZ ((Fintype.equivFin Z).symm z) t)]
  have he := congrFun (congrFun h ((Fintype.equivFin X).symm x)) ((Fintype.equivFin Z).symm z)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.zero_apply] using he

noncomputable def code (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) : BinaryStabilizer (Fintype.card Q) :=
  CSSMatrices.toBinaryStabilizer (onFin HX) (onFin HZ) (onFin_orthogonal HX HZ h)

noncomputable def presentation (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) : GeneratingPresentation (code HX HZ h) :=
  CSSMatrices.presentation (onFin HX) (onFin HZ) (onFin_orthogonal HX HZ h)

/-- Exact support adjacency of all original named X and Z rows. -/
theorem presentation_graph_adj_iff (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) (q r : Fin (Fintype.card Q)) :
    (presentation HX HZ h).graph.Adj q r ↔ q≠r ∧
      ((∃ x : X, HX x ((Fintype.equivFin Q).symm q)≠0 ∧
          HX x ((Fintype.equivFin Q).symm r)≠0) ∨
       (∃ z : Z, HZ z ((Fintype.equivFin Q).symm q)≠0 ∧
          HZ z ((Fintype.equivFin Q).symm r)≠0)) := by
  classical
  have hgraph := GeneratingPresentation.ofFinite_graph_adj_iff
    (C := code HX HZ h) (CSSMatrices.row (onFin HX) (onFin HZ)) rfl q r
  change (presentation HX HZ h).graph.Adj q r ↔ _ at hgraph
  rw [hgraph]
  constructor
  · rintro ⟨hne,i,hq,hr⟩
    refine ⟨hne,?_⟩
    cases i with
    | inl i =>
      exact Or.inl ⟨(Fintype.equivFin X).symm i,
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hq,
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hr⟩
    | inr i =>
      exact Or.inr ⟨(Fintype.equivFin Z).symm i,
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hq,
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hr⟩
  · rintro ⟨hne,hrows⟩
    refine ⟨hne,?_⟩
    rcases hrows with ⟨x,hq,hr⟩ | ⟨z,hq,hr⟩
    · exact ⟨Sum.inl (Fintype.equivFin X x),
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hq,
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hr⟩
    · exact ⟨Sum.inr (Fintype.equivFin Z z),
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hq,
        by simpa [CSSMatrices.row,nonidentityAt,onFin] using hr⟩

end FractionalDimension.FiniteCSS