import FractionalDimension.SubdivisionQubitCount

/-!
# Actual physical subdivision edges have face-grid representatives

Named incidence-edge coverage suffices; no disjoint-face model is used.
The Z-oriented edge parameter is reversed exactly as in the physical gluing.
-/

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

theorem near_rev {L : ℕ} (t s : Fin (L+1)) (h : near t.val s.val) :
    near (Fin.rev t).val (Fin.rev s).val := by
  have ht := t.isLt
  have hs := s.isLt
  simp only [near,Fin.val_rev] at *
  omega

theorem rawUnitAdj_face_representatives (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 0<L) (hcov : FaceEdgeCovered C) (a b : RawVertex C L)
    (hab : rawUnitAdj C L a b) :
    ∃ f : F, ∃ p q : Grid L,
      site C L (.face f p)=site C L a ∧
      site C L (.face f q)=site C L b ∧ gridAdj p q := by
  cases a with
  | oldX x => cases b <;> cases hab
  | oldQ x => cases b <;> cases hab
  | oldZ x => cases b <;> cases hab
  | xEdge e t =>
    cases b with
    | oldX x => cases hab
    | oldQ x => cases hab
    | oldZ x => cases hab
    | zEdge e' s => cases hab
    | face f q => cases hab
    | xEdge e' s =>
      rcases hab with ⟨rfl,hnear⟩
      obtain ⟨f,h0|h1⟩ := hcov.1 e
      · have he : e=⟨(C.x f,C.q0 f),C.xq0 f⟩ := Subtype.ext h0
        subst e
        exact ⟨f,(t,0),(s,0),bottom_gluing C L hL f t,
          bottom_gluing C L hL f s,Or.inl ⟨hnear,rfl⟩⟩
      · have he : e=⟨(C.x f,C.q1 f),C.xq1 f⟩ := Subtype.ext h1
        subst e
        exact ⟨f,(0,t),(0,s),left_gluing C L hL f t,
          left_gluing C L hL f s,Or.inr ⟨rfl,hnear⟩⟩
  | zEdge e t =>
    cases b with
    | oldX x => cases hab
    | oldQ x => cases hab
    | oldZ x => cases hab
    | xEdge e' s => cases hab
    | face f q => cases hab
    | zEdge e' s =>
      rcases hab with ⟨rfl,hnear⟩
      obtain ⟨f,h0|h1⟩ := hcov.2 e
      · have he : e=⟨(C.z f,C.q0 f),C.zq0 f⟩ := Subtype.ext h0
        subst e
        refine ⟨f,(Fin.last L,Fin.rev t),(Fin.last L,Fin.rev s),?_,?_,
          Or.inr ⟨rfl,near_rev t s hnear⟩⟩
        · simpa only [Fin.rev_rev] using right_gluing C L hL f (Fin.rev t)
        · simpa only [Fin.rev_rev] using right_gluing C L hL f (Fin.rev s)
      · have he : e=⟨(C.z f,C.q1 f),C.zq1 f⟩ := Subtype.ext h1
        subst e
        refine ⟨f,(Fin.rev t,Fin.last L),(Fin.rev s,Fin.last L),?_,?_,
          Or.inl ⟨near_rev t s hnear,rfl⟩⟩
        · simpa only [Fin.rev_rev] using top_gluing C L hL f (Fin.rev t)
        · simpa only [Fin.rev_rev] using top_gluing C L hL f (Fin.rev s)
  | face f p =>
    cases b with
    | oldX x => cases hab
    | oldQ x => cases hab
    | oldZ x => cases hab
    | xEdge e' s => cases hab
    | zEdge e' s => cases hab
    | face f' q =>
      rcases hab with ⟨rfl,hpq⟩
      exact ⟨f,p,q,rfl,rfl,hpq⟩

/-- Every deduplicated physical adjacency is an actual unit grid adjacency
in one named original square. -/
theorem unitAdj_face_representatives (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 0<L) (hcov : FaceEdgeCovered C) (v w : Site C L)
    (hvw : UnitAdj C L v w) :
    ∃ f : F, ∃ p q : Grid L,
      site C L (.face f p)=v ∧ site C L (.face f q)=w ∧ gridAdj p q := by
  obtain ⟨a,b,ha,hb,hab⟩ := hvw
  obtain ⟨f,p,q,hp,hq,hpq⟩ := rawUnitAdj_face_representatives C L hL hcov a b hab
  exact ⟨f,p,q,hp.trans ha,hq.trans hb,hpq⟩

end FractionalDimension.Subdivision

#print axioms FractionalDimension.Subdivision.rawUnitAdj_face_representatives
#print axioms FractionalDimension.Subdivision.unitAdj_face_representatives