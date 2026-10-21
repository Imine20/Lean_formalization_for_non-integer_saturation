import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity of the actual face-overlap graph from an original link

The generic lemmas use the given face endpoints and retain every face ID.
A face step means sharing a real original endpoint; no geometric shortcut,
path-congestion estimate, or replacement pairing is assumed.
-/

namespace FractionalDimension.Subdivision

variable {Q F : Type*}

/-- Two distinct actual faces are adjacent when they share an endpoint. -/
def endpointOverlapGraph (q0 q1 : F → Q) : SimpleGraph F where
  Adj f g := f ≠ g ∧
    (q0 f = q0 g ∨ q0 f = q1 g ∨ q1 f = q0 g ∨ q1 f = q1 g)
  symm := by
    constructor
    rintro f g ⟨hne, h | h | h | h⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h.symm))⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h.symm)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr h.symm))⟩
  loopless := by constructor; intro f h; exact h.1 rfl

/-- Sharing an actual endpoint gives a face-overlap walk, allowing equality. -/
theorem endpointOverlapGraph_reachable_of_common (q0 q1 : F → Q)
    (f g : F) (a : Q) (hf : q0 f = a ∨ q1 f = a)
    (hg : q0 g = a ∨ q1 g = a) :
    (endpointOverlapGraph q0 q1).Reachable f g := by
  by_cases heq : f = g
  · subst g; exact SimpleGraph.Reachable.refl f
  apply SimpleGraph.Adj.reachable
  refine ⟨heq, ?_⟩
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact Or.inl (hf.trans hg.symm)
  · exact Or.inr (Or.inl (hf.trans hg.symm))
  · exact Or.inr (Or.inr (Or.inl (hf.trans hg.symm)))
  · exact Or.inr (Or.inr (Or.inr (hf.trans hg.symm)))

/-- An original link walk lifts to a walk of its actual face IDs. -/
theorem endpointOverlapGraph_reachable_of_walk
    (G : SimpleGraph Q) (q0 q1 : F → Q)
    (hcover : ∀ a b, G.Adj a b →
      ∃ f, (q0 f = a ∧ q1 f = b) ∨ (q1 f = a ∧ q0 f = b))
    {a b : Q} (w : G.Walk a b) (f g : F)
    (hf : q0 f = a ∨ q1 f = a) (hg : q0 g = b ∨ q1 g = b) :
    (endpointOverlapGraph q0 q1).Reachable f g := by
  induction w generalizing f with
  | nil => exact endpointOverlapGraph_reachable_of_common q0 q1 f g _ hf hg
  | @cons a b c hab w ih =>
    obtain ⟨k, hk⟩ := hcover a b hab
    have hka : q0 k = a ∨ q1 k = a := hk.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hkb : q0 k = b ∨ q1 k = b := hk.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    exact (endpointOverlapGraph_reachable_of_common q0 q1 f k a hf hka).trans (ih k hkb hg)

/-- A connected original link makes its actual face-overlap graph preconnected.
No nonempty-face assumption is needed for this universally quantified result. -/
theorem endpointOverlapGraph_preconnected
    (G : SimpleGraph Q) (hG : G.Preconnected) (q0 q1 : F → Q)
    (hcover : ∀ a b, G.Adj a b →
      ∃ f, (q0 f = a ∧ q1 f = b) ∨ (q1 f = a ∧ q0 f = b)) :
    (endpointOverlapGraph q0 q1).Preconnected := by
  intro f g
  obtain ⟨w⟩ := hG (q0 f) (q0 g)
  exact endpointOverlapGraph_reachable_of_walk G q0 q1 hcover w f g (Or.inl rfl) (Or.inl rfl)

/-- A function agreeing across every edge agrees along every actual walk. -/
theorem gauge_eq_of_walk {A B : Type*} (G : SimpleGraph A) (gauge : A → B)
    (hedge : ∀ a b, G.Adj a b → gauge a = gauge b)
    {a b : A} (w : G.Walk a b) : gauge a = gauge b := by
  induction w with
  | nil => rfl
  | cons hab w ih => exact (hedge _ _ hab).trans ih

/-- Nonconstant face gauges differ across some real shared-endpoint seam. -/
theorem unequal_gauges_have_shared_endpoint {B : Type*}
    (G : SimpleGraph Q) (hG : G.Preconnected) (q0 q1 : F → Q)
    (hcover : ∀ a b, G.Adj a b →
      ∃ f, (q0 f = a ∧ q1 f = b) ∨ (q1 f = a ∧ q0 f = b))
    (gauge : F → B) (hne : ∃ f g, gauge f ≠ gauge g) :
    ∃ f g, gauge f ≠ gauge g ∧
      (q0 f = q0 g ∨ q0 f = q1 g ∨ q1 f = q0 g ∨ q1 f = q1 g) := by
  classical
  by_contra h
  have heq : ∀ f g, (endpointOverlapGraph q0 q1).Adj f g → gauge f = gauge g := by
    intro f g hfg
    by_contra hne
    exact h ⟨f, g, hne, hfg.2⟩
  obtain ⟨f, g, hfg⟩ := hne
  obtain ⟨w⟩ := endpointOverlapGraph_preconnected G hG q0 q1 hcover f g
  exact hfg (gauge_eq_of_walk _ gauge heq w)

end FractionalDimension.Subdivision
