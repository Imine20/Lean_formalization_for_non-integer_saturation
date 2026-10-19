import FractionalDimension.FiniteCSS

namespace FractionalDimension.FiniteCSS
variable {X Q Z : Type*} [Fintype X] [Fintype Q] [Fintype Z]

/-- Actual named physical rows, changing only the physical qubit labels. -/
noncomputable def namedRow (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :
    X⊕Z → Pauli (Fintype.card Q)
  | .inl x => ((fun q => HX x ((Fintype.equivFin Q).symm q)),0)
  | .inr z => (0,(fun q => HZ z ((Fintype.equivFin Q).symm q)))

omit [Fintype X] [Fintype Z] in
theorem namedRow_nonidentity_iff (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (i : X⊕Z) (q : Fin (Fintype.card Q)) :
    nonidentityAt (namedRow HX HZ i) q ↔
      (match i with
      | .inl x => HX x ((Fintype.equivFin Q).symm q)≠0
      | .inr z => HZ z ((Fintype.equivFin Q).symm q)≠0) := by
  cases i <;> simp [namedRow,nonidentityAt]

theorem namedRow_eq_row_reindex (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (i : X⊕Z) :
    namedRow HX HZ i =
      CSSMatrices.row (onFin HX) (onFin HZ)
        ((Equiv.sumCongr (Fintype.equivFin X) (Fintype.equivFin Z)) i) := by
  cases i <;> simp [namedRow,CSSMatrices.row] <;> funext q <;> simp [onFin]

theorem range_namedRow (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :
    Set.range (namedRow HX HZ) = Set.range (CSSMatrices.row (onFin HX) (onFin HZ)) := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(Equiv.sumCongr (Fintype.equivFin X) (Fintype.equivFin Z)) i,
      (namedRow_eq_row_reindex HX HZ i).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (Equiv.sumCongr (Fintype.equivFin X) (Fintype.equivFin Z)).surjective i
    exact ⟨j,(namedRow_eq_row_reindex HX HZ j).trans (congrArg _ hj)⟩

/-- Every original actual X/Z row retained, on the genuine CSS stabilizer. -/
noncomputable def namedPresentation (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) : GeneratingPresentation (code HX HZ h) :=
  GeneratingPresentation.ofFinite (namedRow HX HZ) (by
    change Submodule.span F2 (Set.range (namedRow HX HZ)) =
      Submodule.span F2 (Set.range (CSSMatrices.row (onFin HX) (onFin HZ)))
    rw [range_namedRow])

noncomputable def namedGeneratorLabel (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) :
    Fin (namedPresentation HX HZ h).generatorCount ≃ X⊕Z :=
  (Fintype.equivFin (X⊕Z)).symm

@[simp] theorem namedPresentation_generator (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) (i : Fin (namedPresentation HX HZ h).generatorCount) :
    (namedPresentation HX HZ h).generator i =
      namedRow HX HZ (namedGeneratorLabel HX HZ h i) := rfl

theorem namedPresentation_nonidentity_iff (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) (i : Fin (namedPresentation HX HZ h).generatorCount)
    (q : Fin (Fintype.card Q)) :
    nonidentityAt ((namedPresentation HX HZ h).generator i) q ↔
      (match namedGeneratorLabel HX HZ h i with
      | .inl x => HX x ((Fintype.equivFin Q).symm q)≠0
      | .inr z => HZ z ((Fintype.equivFin Q).symm q)≠0) := by
  rw [namedPresentation_generator,namedRow_nonidentity_iff]

end FractionalDimension.FiniteCSS
