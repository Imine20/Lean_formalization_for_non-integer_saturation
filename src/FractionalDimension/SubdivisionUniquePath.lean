import FractionalDimension.SubdivisionEdgewise

namespace FractionalDimension.Subdivision
variable {X Q Z F E : Type*}

/-- The specified original data corner of one named Tanner square. -/
def qCorner (C : TannerSquares X Q Z F) (f : F) (i : Fin 2) : Q :=
  if i = 0 then C.q0 f else C.q1 f

/-- An original X-Q-Z path is represented by this particular named face corner. -/
def PathMatch (C : TannerSquares X Q Z F) (x : X) (q : Q) (z : Z)
    (p : F × Fin 2) : Prop := C.x p.1 = x ∧ C.z p.1 = z ∧ qCorner C p.1 p.2 = q

variable [Fintype Q] [LinearOrder Q] [DecidableEq E]

/-- A corner's original data ID is its exact sorted paired-list entry. -/
theorem edgewise_qCorner
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (tag : X → Z → Q → E)
    (heven : ∀ x z e, Even (Fintype.card (FiberCommon HX HZ tag x z e)))
    (f : EdgewiseFaceIndex HX HZ tag) (i : Fin 2) :
    qCorner (edgewiseSquares HX HZ tag heven) f i =
      (sortedPairEquiv (FiberCommon HX HZ tag f.1 f.2.1 f.2.2.1)
        (heven f.1 f.2.1 f.2.2.1) (f.2.2.2, i)).val := by
  fin_cases i <;> rfl

/-- Consecutive edgewise pairing retains every original path in exactly one
named square corner, with no multiplicity from the shared face boundary. -/
theorem edgewise_unique_path
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (tag : X → Z → Q → E)
    (heven : ∀ x z e, Even (Fintype.card (FiberCommon HX HZ tag x z e)))
    (x : X) (q : Q) (z : Z) (hx : HX x q = 1) (hz : HZ z q = 1) :
    ∃! p : EdgewiseFaceIndex HX HZ tag × Fin 2,
      PathMatch (edgewiseSquares HX HZ tag heven) x q z p := by
  let eqv := edgewisePathEquiv HX HZ tag heven x z
  let a := eqv.symm ⟨q, hx, hz⟩
  let f : EdgewiseFaceIndex HX HZ tag := ⟨x, z, a.1, a.2.1⟩
  have hval : (eqv a).val = q := congrArg Subtype.val (eqv.apply_symm_apply ⟨q, hx, hz⟩)
  refine ⟨(f, a.2.2), ⟨rfl, rfl, ?_⟩, ?_⟩
  · rw [edgewise_qCorner]
    exact hval
  · rintro ⟨⟨y, w, e, k⟩, i⟩ ⟨hy, hw, hq⟩
    change y = x at hy
    change w = z at hw
    subst y
    subst w
    rw [edgewise_qCorner] at hq
    have heq : eqv ⟨e, k, i⟩ = eqv a := Subtype.ext (hq.trans hval.symm)
    have ha : (⟨e, k, i⟩ : Σ e : E,
        Fin (Fintype.card (FiberCommon HX HZ tag x z e) / 2) × Fin 2) = a := eqv.injective heq
    exact congrArg (fun b : Σ e : E,
      Fin (Fintype.card (FiberCommon HX HZ tag x z e) / 2) × Fin 2 =>
        ((⟨x, z, b.1, b.2.1⟩ : EdgewiseFaceIndex HX HZ tag), b.2.2)) ha

end FractionalDimension.Subdivision