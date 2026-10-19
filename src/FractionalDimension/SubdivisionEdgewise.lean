import FractionalDimension.SubdivisionPairing
import Mathlib.Data.Finset.Sort

/-!
# Edgewise consecutive pairing in the manuscript's original physical recipe

A face ID includes both check IDs, the individually labeled shared left-right
edge ID, and the pair index. Common qubits are paired consecutively in their
given linear order. The generic arbitrary pairing in SubdivisionPairing is
not substituted for this construction.
-/

namespace FractionalDimension.Subdivision

variable {X Q Z E : Type*} [Fintype Q] [DecidableEq E]

abbrev FiberCommon (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (edgeTag : X → Z → Q → E) (x : X) (z : Z) (e : E) :=
  {q : Q // HX x q = 1 ∧ HZ z q = 1 ∧ edgeTag x z q = e}

/-- The exact finite edge-fiber parity follows from its computed binary dot sum. -/
theorem fiber_card_even_of_dot_zero
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (edgeTag : X → Z → Q → E)
    (x : X) (z : Z) (e : E)
    (h : (∑ q : Q, if edgeTag x z q = e then HX x q * HZ z q else 0) = 0) :
    Even (Fintype.card (FiberCommon HX HZ edgeTag x z e)) := by
  classical
  have hcount :
      (∑ q : Q, if edgeTag x z q = e then HX x q * HZ z q else 0) =
        (Fintype.card (FiberCommon HX HZ edgeTag x z e) : F2) := by
    calc
      _ = ∑ q : Q, if HX x q = 1 ∧ HZ z q = 1 ∧ edgeTag x z q = e then (1 : F2) else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        rcases f2_eq_zero_or_one (HX x q) with hx | hx <;>
          rcases f2_eq_zero_or_one (HZ z q) with hz | hz <;>
          by_cases he : edgeTag x z q = e <;> simp [hx, hz, he]
      _ = (Fintype.card (FiberCommon HX HZ edgeTag x z e) : F2) := by
        simpa only [Fintype.card_subtype] using
          (Finset.sum_boole
            (fun q : Q => HX x q = 1 ∧ HZ z q = 1 ∧ edgeTag x z q = e) Finset.univ :
            (∑ q : Q, if HX x q = 1 ∧ HZ z q = 1 ∧ edgeTag x z q = e then (1 : F2) else 0) = _)
  rw [hcount] at h
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h)

theorem half_card_mul_two (A : Type*) [Fintype A] (h : Even (Fintype.card A)) :
    Fintype.card A / 2 * 2 = Fintype.card A := by
  obtain ⟨k, hk⟩ := h
  omega

/-- Pair indices and side 0/1 enumerate the sorted list at ranks 2k and 2k+1. -/
noncomputable def sortedPairEquiv (A : Type*) [Fintype A] [LinearOrder A]
    (h : Even (Fintype.card A)) :
    (Fin (Fintype.card A / 2) × Fin 2) ≃ A :=
  finProdFinEquiv.trans ((finCongr (half_card_mul_two A h)).trans
    (Fintype.orderIsoFinOfCardEq A rfl).toEquiv)

theorem sortedPairEquiv_increasing (A : Type*) [Fintype A] [LinearOrder A]
    (h : Even (Fintype.card A)) (k : Fin (Fintype.card A / 2)) :
    sortedPairEquiv A h (k, 0) < sortedPairEquiv A h (k, 1) := by
  unfold sortedPairEquiv
  apply (Fintype.orderIsoFinOfCardEq A rfl).strictMono
  change 0 + 2 * (k : ℕ) < 1 + 2 * (k : ℕ)
  omega

variable [LinearOrder Q]

/-- The exact face labels include the original shared edge ID. -/
abbrev EdgewiseFaceIndex (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (edgeTag : X → Z → Q → E) :=
  Σ x : X, Σ z : Z, Σ e : E, Fin (Fintype.card (FiberCommon HX HZ edgeTag x z e) / 2)

noncomputable def edgewiseSquares
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (edgeTag : X → Z → Q → E)
    (heven : ∀ x z e, Even (Fintype.card (FiberCommon HX HZ edgeTag x z e))) :
    TannerSquares X Q Z (EdgewiseFaceIndex HX HZ edgeTag) where
  HX := HX
  HZ := HZ
  x := fun f => f.1
  z := fun f => f.2.1
  q0 := fun f => (sortedPairEquiv (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, 0)).val
  q1 := fun f => (sortedPairEquiv (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, 1)).val
  q_ne := by
    intro f heq
    have hlt := sortedPairEquiv_increasing (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
      (heven f.1 f.2.1 f.2.2.1) f.2.2.2
    exact (ne_of_lt hlt) (Subtype.ext heq)
  xq0 := fun f => (sortedPairEquiv (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, 0)).property.1
  xq1 := fun f => (sortedPairEquiv (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, 1)).property.1
  zq0 := fun f => (sortedPairEquiv (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, 0)).property.2.1
  zq1 := fun f => (sortedPairEquiv (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, 1)).property.2.1

/-- The two qubit corners are consecutive in the prescribed old-qubit order. -/
theorem edgewiseSquares_q0_lt_q1
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (edgeTag : X → Z → Q → E)
    (heven : ∀ x z e, Even (Fintype.card (FiberCommon HX HZ edgeTag x z e)))
    (f : EdgewiseFaceIndex HX HZ edgeTag) :
    (edgewiseSquares HX HZ edgeTag heven).q0 f <
      (edgewiseSquares HX HZ edgeTag heven).q1 f :=
  sortedPairEquiv_increasing (FiberCommon HX HZ edgeTag f.1 f.2.1 f.2.2.1)
    (heven f.1 f.2.1 f.2.2.1) f.2.2.2

noncomputable def fiberCommonEquiv
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (edgeTag : X → Z → Q → E)
    (x : X) (z : Z) :
    (Σ e : E, FiberCommon HX HZ edgeTag x z e) ≃ Common HX HZ x z where
  toFun p := ⟨p.2.val, p.2.property.1, p.2.property.2.1⟩
  invFun q := ⟨edgeTag x z q.val, ⟨q.val, q.property.1, q.property.2, rfl⟩⟩
  left_inv := by
    rintro ⟨e, q, hx, hz, he⟩
    cases he
    rfl
  right_inv := by
    rintro ⟨q, hx, hz⟩
    rfl

/-- Every original path is retained exactly once with its actual shared-edge tag. -/
noncomputable def edgewisePathEquiv
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (edgeTag : X → Z → Q → E)
    (heven : ∀ x z e, Even (Fintype.card (FiberCommon HX HZ edgeTag x z e)))
    (x : X) (z : Z) :
    (Σ e : E, Fin (Fintype.card (FiberCommon HX HZ edgeTag x z e) / 2) × Fin 2) ≃
      Common HX HZ x z :=
  (Equiv.sigmaCongrRight (fun e =>
    sortedPairEquiv (FiberCommon HX HZ edgeTag x z e) (heven x z e))).trans
      (fiberCommonEquiv HX HZ edgeTag x z)

end FractionalDimension.Subdivision
