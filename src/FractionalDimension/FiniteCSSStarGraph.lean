import FractionalDimension.FiniteCSSNamedRows
import FractionalDimension.StarCompletion

namespace FractionalDimension.FiniteCSS
variable {X Q Z V W : Type*} [Fintype X] [Fintype Q] [Fintype Z]

noncomputable def namedEntry (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (i : X⊕Z) (q : Q) : F2 :=
  match i with | .inl x => HX x q | .inr z => HZ z q

/-- The manuscript's original rows and every nonzero same-center pair once. -/
noncomputable def namedStarPresentation (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) (center : X⊕Z→V) : GeneratingPresentation (code HX HZ h) :=
  (namedPresentation HX HZ h).starCompletion (fun i => center (namedGeneratorLabel HX HZ h i))

/-- Exact finite relabeling transfers genuine row support/corner coverage to
the actual star-completed CSS presentation on precisely its physical qubits. -/
theorem namedStarPresentation_graph (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (h : HX*HZ.transpose=0) (center : X⊕Z→V) (π : Q→W) (Inc : W→V→Prop)
    (hInc : ∀ c, ∃ v, Inc c v)
    (hsupport : ∀ i q, namedEntry HX HZ i q≠0 → Inc (π q) (center i))
    (hcorner : ∀ q v, Inc (π q) v →
      ∃ i, center i=v ∧ namedEntry HX HZ i q≠0) :
    (namedStarPresentation HX HZ h center).graph =
      MetricTransport.cliqueBlowup (GeneratingPresentation.intersectionGraph Inc)
        (fun q => π ((Fintype.equivFin Q).symm q)) := by
  apply GeneratingPresentation.starCompletion_graph_eq_cliqueBlowup
    (namedPresentation HX HZ h) _ _ Inc hInc
  · intro i q hi
    have he := (namedPresentation_nonidentity_iff HX HZ h i q).mp hi
    apply hsupport _ _
    cases hl : namedGeneratorLabel HX HZ h i <;> simpa only [hl,namedEntry] using he
  · intro q v hv
    obtain ⟨i,hi,he⟩ := hcorner ((Fintype.equivFin Q).symm q) v hv
    let j := (namedGeneratorLabel HX HZ h).symm i
    refine ⟨j,?_,?_⟩
    · change center (namedGeneratorLabel HX HZ h j)=v
      simpa only [j,Equiv.apply_symm_apply] using hi
    · apply (namedPresentation_nonidentity_iff HX HZ h j q).mpr
      have hj : namedEntry HX HZ (namedGeneratorLabel HX HZ h j)
          ((Fintype.equivFin Q).symm q)≠0 := by
        simpa only [j,Equiv.apply_symm_apply] using he
      cases hl : namedGeneratorLabel HX HZ h j <;> simpa only [hl,namedEntry] using hj

end FractionalDimension.FiniteCSS
