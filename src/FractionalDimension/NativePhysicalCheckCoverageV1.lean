import FractionalDimension.NativeCheckFacePointFibersV1

/-! SOURCE_NOT_COMPILED. Actual checks have old-check or genuine face representatives.
Old X/Z rows are kept separately; no nonzero-row or all-face-coverage hypothesis is added.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPlacement TannerPhysicalPlacement Subdivision
noncomputable section

variable {X Q Z F : Type*}

def physicalCheckSite (C : TannerSquares X Q Z F) (L : ℕ) : PhysicalCheck C L → Site C L
  | .inl x => x.val
  | .inr z => z.val

theorem physicalCheckSite_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (physicalCheckSite C L) := by
  intro p q hpq
  rcases p with p | p <;> rcases q with q | q
  · exact congrArg Sum.inl (Subtype.ext hpq)
  · have h := congrArg (level C L) hpq
    change level C L p.val = level C L q.val at h
    rw [p.property, q.property] at h
    norm_num at h
  · have h := congrArg (level C L) hpq
    change level C L p.val = level C L q.val at h
    rw [p.property, q.property] at h
    norm_num at h
  · exact congrArg Sum.inr (Subtype.ext hpq)

/-- True normal forms and actual edge gluings, not a qubit representation theorem. -/
theorem physicalCheck_old_or_face (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hEdge : FaceEdgeCovered C) (w : PhysicalCheck C L) :
    (∃ x : X, physicalCheckSite C L w = site C L (.oldX x)) ∨
    (∃ z : Z, physicalCheckSite C L w = site C L (.oldZ z)) ∨
    (∃ f : F, ∃ p : Grid L, physicalCheckSite C L w = site C L (.face f p)) := by
  have hL : 0 < L := by omega
  rcases w with w | w
  · rcases xSite_normal_form C L hodd w with ⟨x,hx⟩ | ⟨e,t,_,_,_,he⟩ |
      ⟨f,p,_,_,_,hf⟩
    · exact Or.inl ⟨x,hx⟩
    · obtain ⟨f,hf | hf⟩ := hEdge.1 e
      · have hedge : (⟨(C.x f,C.q0 f),C.xq0 f⟩ : XEdge C) = e := Subtype.ext hf.symm
        have hglue : site C L (.face f (t,0)) = site C L (.xEdge e t) := by
          rw [bottom_gluing C L hL, hedge]
        exact Or.inr (Or.inr ⟨f,(t,0),he.trans hglue.symm⟩)
      · have hedge : (⟨(C.x f,C.q1 f),C.xq1 f⟩ : XEdge C) = e := Subtype.ext hf.symm
        have hglue : site C L (.face f (0,t)) = site C L (.xEdge e t) := by
          rw [left_gluing C L hL, hedge]
        exact Or.inr (Or.inr ⟨f,(0,t),he.trans hglue.symm⟩)
    · exact Or.inr (Or.inr ⟨f,p,hf⟩)
  · rcases zSite_normal_form C L hodd w with ⟨z,hz⟩ | ⟨e,t,_,_,_,he⟩ |
      ⟨f,p,_,_,_,hf⟩
    · exact Or.inr (Or.inl ⟨z,hz⟩)
    · obtain ⟨f,hf | hf⟩ := hEdge.2 e
      · have hedge : (⟨(C.z f,C.q0 f),C.zq0 f⟩ : ZEdge C) = e := Subtype.ext hf.symm
        have hglue : site C L (.face f (Fin.last L,Fin.rev t)) = site C L (.zEdge e t) := by
          rw [right_gluing C L hL]
          simp only [hedge, Fin.rev_rev]
        exact Or.inr (Or.inr ⟨f,(Fin.last L,Fin.rev t),he.trans hglue.symm⟩)
      · have hedge : (⟨(C.z f,C.q1 f),C.zq1 f⟩ : ZEdge C) = e := Subtype.ext hf.symm
        have hglue : site C L (.face f (Fin.rev t,Fin.last L)) = site C L (.zEdge e t) := by
          rw [top_gluing C L hL]
          simp only [hedge, Fin.rev_rev]
        exact Or.inr (Or.inr ⟨f,(Fin.rev t,Fin.last L),he.trans hglue.symm⟩)
    · exact Or.inr (Or.inr ⟨f,p,hf⟩)

end
end FractionalDimension.NativeCarrierCenterFibersV1
