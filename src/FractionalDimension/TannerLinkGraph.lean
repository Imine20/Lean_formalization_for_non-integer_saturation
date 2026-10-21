import FractionalDimension.TannerSubdivision
import FractionalDimension.LinkedSupportGeneralPairing

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

def xLinkGraph (C : TannerSquares X Q Z F) (x : X) :
    SimpleGraph {q : Q // C.HX x q = 1} where
  Adj a b := ∃ f, C.x f = x ∧
    (C.q0 f = a.val ∧ C.q1 f = b.val ∨ C.q1 f = a.val ∧ C.q0 f = b.val)
  symm := by
    constructor
    rintro a b ⟨f, hx, h | h⟩
    · exact ⟨f, hx, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨f, hx, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    constructor
    rintro a ⟨f, _, h | h⟩
    · exact C.q_ne f (h.1.trans h.2.symm)
    · exact C.q_ne f (h.2.trans h.1.symm)

def zLinkGraph (C : TannerSquares X Q Z F) (z : Z) :
    SimpleGraph {q : Q // C.HZ z q = 1} where
  Adj a b := ∃ f, C.z f = z ∧
    (C.q0 f = a.val ∧ C.q1 f = b.val ∨ C.q1 f = a.val ∧ C.q0 f = b.val)
  symm := by
    constructor
    rintro a b ⟨f, hz, h | h⟩
    · exact ⟨f, hz, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨f, hz, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    constructor
    rintro a ⟨f, _, h | h⟩
    · exact C.q_ne f (h.1.trans h.2.symm)
    · exact C.q_ne f (h.2.trans h.1.symm)

variable [Fintype Q] [LinearOrder Q] {E : Type*} [DecidableEq E]

/-- Cancellation uses the exact sorted pair ranks, without choosing another matching. -/
theorem sorted_fiber_weight_zero
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (tag : X → Z → Q → E)
    (heven : ∀ x z e, Even (Fintype.card (FiberCommon HX HZ tag x z e)))
    (w : Q → F2)
    (x : X) (z : Z) (e : E)
    (hclosed : ∀ k, w ((edgewiseSquares HX HZ tag heven).q0 ⟨x,z,e,k⟩) =
      w ((edgewiseSquares HX HZ tag heven).q1 ⟨x,z,e,k⟩)) :
    (∑ q : Q, if tag x z q = e then w q * HX x q * HZ z q else 0) = 0 := by
  classical
  let A := FiberCommon HX HZ tag x z e
  have hs : (∑ q : Q, if tag x z q = e then w q * HX x q * HZ z q else 0) =
      ∑ q : A, w q.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun q =>
      HX x q = 1 ∧ HZ z q = 1 ∧ tag x z q = e)) (by intro q; simp) w]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rcases f2_eq_zero_or_one (HX x q) with hx | hx <;>
      rcases f2_eq_zero_or_one (HZ z q) with hz | hz <;>
      by_cases ht : tag x z q = e <;> simp [hx, hz, ht]
  rw [hs, ← (sortedPairEquiv A (heven x z e)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro k _
  rw [Fin.sum_univ_two]
  have hc := hclosed k
  change w ((sortedPairEquiv A (heven x z e) (k, 0)).val) =
    w ((sortedPairEquiv A (heven x z e) (k, 1)).val) at hc
  rw [hc]
  exact ZModModule.add_self _

/-- A component indicator is a binary weight constant on every graph edge. -/
theorem support_graph_connected_of_weights {Q : Type*} (p : Q → Prop)
    (H : SimpleGraph {q // p q}) [Nonempty {q // p q}]
    (hrigid : ∀ w : Q → F2,
      (∀ a b, H.Adj a b → w a.val = w b.val) →
      ∀ a b : {q // p q}, w a.val = w b.val) : H.Connected := by
  classical
  refine ⟨?_⟩
  intro a b
  let w : Q → F2 := fun q => if ∃ h : p q, H.Reachable a ⟨q,h⟩ then 1 else 0
  have hw (q : {q // p q}) : w q.val = if H.Reachable a q then 1 else 0 := by
    have he : (∃ h : p q.val, H.Reachable a ⟨q.val,h⟩) ↔ H.Reachable a q := by
      exact ⟨fun ⟨_,hr⟩ => hr, fun hr => ⟨q.property,hr⟩⟩
    simp only [w, he]
  have hc : ∀ c d, H.Adj c d → w c.val = w d.val := by
    intro c d hcd
    have he : H.Reachable a c ↔ H.Reachable a d :=
      ⟨fun h => h.trans hcd.reachable, fun h => h.trans hcd.symm.reachable⟩
    rw [hw c, hw d, he]
  have hab := hrigid w hc a b
  rw [hw a, hw b, if_pos (SimpleGraph.Reachable.refl a)] at hab
  by_contra hn
  simp [hn] at hab

end FractionalDimension.Subdivision
