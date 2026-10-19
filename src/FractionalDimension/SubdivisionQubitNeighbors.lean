import FractionalDimension.SubdivisionEdgeEdge

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

/-- Old physical data touches exactly the last check on each of its original
X-Q and Z-Q incidence chains, with all shared face copies deduplicated. -/
theorem oldQ_unitAdj_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (q : Q) (w : Site C L) :
    UnitAdj C L (site C L (.oldQ q)) w ↔
      (∃ e : XEdge C, e.val.2 = q ∧ w = site C L (.xEdge e (lastStep L hL))) ∨
      (∃ e : ZEdge C, e.val.2 = q ∧ w = site C L (.zEdge e (lastStep L hL))) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hk := (site_eq_iff_key_eq C L a (.oldQ q)).mp ha
    change rawKey C L a = VertexKey.oldQ q at hk
    cases a with
    | oldX x => cases b <;> cases hab
    | oldQ r => cases b <;> cases hab
    | oldZ z => cases b <;> cases hab
    | xEdge e t =>
      dsimp only [rawKey] at hk
      split_ifs at hk with ht0 htL
      have hq : e.val.2 = q := VertexKey.oldQ.inj hk
      have ht : t = Fin.last L := Fin.ext htL
      subst t
      cases b with
      | oldX x => cases hab
      | oldQ r => cases hab
      | oldZ z => cases hab
      | zEdge d s => cases hab
      | face f p => cases hab
      | xEdge d s =>
        rcases hab with ⟨rfl, hts⟩
        have hs : s = lastStep L hL := by
          apply Fin.ext
          simp only [lastStep, Fin.val_rev]
          change (s : ℕ) = L + 1 - 1 - 1
          have hsB := s.isLt
          simp only [near, Fin.val_last] at hts
          omega
        subst s
        exact Or.inl ⟨e, hq, hb.symm⟩
    | zEdge e t =>
      dsimp only [rawKey] at hk
      split_ifs at hk with ht0 htL
      have hq : e.val.2 = q := VertexKey.oldQ.inj hk
      have ht : t = Fin.last L := Fin.ext htL
      subst t
      cases b with
      | oldX x => cases hab
      | oldQ r => cases hab
      | oldZ z => cases hab
      | xEdge d s => cases hab
      | face f p => cases hab
      | zEdge d s =>
        rcases hab with ⟨rfl, hts⟩
        have hs : s = lastStep L hL := by
          apply Fin.ext
          simp only [lastStep, Fin.val_rev]
          change (s : ℕ) = L + 1 - 1 - 1
          have hsB := s.isLt
          simp only [near, Fin.val_last] at hts
          omega
        subst s
        exact Or.inr ⟨e, hq, hb.symm⟩
    | face f p =>
      change faceKey C L f p.1 p.2 = VertexKey.oldQ q at hk
      have hside : (p = (Fin.last L, 0) ∧ C.q0 f = q) ∨
          (p = (0, Fin.last L) ∧ C.q1 f = q) := by
        unfold faceKey at hk
        split_ifs at hk with h00 hL0 hLL h0L hv0 huL hvL hu0
        · exact Or.inl ⟨Prod.ext (Fin.ext hL0.1) (Fin.ext hL0.2), VertexKey.oldQ.inj hk⟩
        · exact Or.inr ⟨Prod.ext (Fin.ext h0L.1) (Fin.ext h0L.2), VertexKey.oldQ.inj hk⟩
      cases b with
      | oldX x => cases hab
      | oldQ r => cases hab
      | oldZ z => cases hab
      | xEdge e t => cases hab
      | zEdge e t => cases hab
      | face g r =>
        rcases hab with ⟨rfl, hpr⟩
        rcases hside with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · rcases hpr with ⟨hnear, hv⟩ | ⟨hu, hnear⟩
          · have hr : r = (lastStep L hL, 0) := by
              apply Prod.ext
              · apply Fin.ext
                simp only [lastStep, Fin.val_rev]
                change (r.1 : ℕ) = L + 1 - 1 - 1
                simp only [near, Fin.val_last] at hnear
                have := r.1.isLt
                omega
              · exact hv.symm
            subst r
            exact Or.inl ⟨⟨(C.x f, C.q0 f), C.xq0 f⟩, hq,
              hb.symm.trans (bottom_gluing C L hL f (lastStep L hL))⟩
          · have hr : r = (Fin.last L, firstStep L hL) := by
              refine Prod.ext (show r.1 = _ from hu.symm) ?_
              apply Fin.ext
              change (r.2 : ℕ) = 1
              simp only [near, Fin.val_zero] at hnear
              omega
            subst r
            exact Or.inr ⟨⟨(C.z f, C.q0 f), C.zq0 f⟩, hq,
              hb.symm.trans (right_gluing C L hL f (firstStep L hL))⟩
        · rcases hpr with ⟨hnear, hv⟩ | ⟨hu, hnear⟩
          · have hr : r = (firstStep L hL, Fin.last L) := by
              refine Prod.ext ?_ (show r.2 = Fin.last L from hv.symm)
              apply Fin.ext
              change (r.1 : ℕ) = 1
              simp only [near, Fin.val_zero] at hnear
              omega
            subst r
            exact Or.inr ⟨⟨(C.z f, C.q1 f), C.zq1 f⟩, hq,
              hb.symm.trans (top_gluing C L hL f (firstStep L hL))⟩
          · have hr : r = (0, lastStep L hL) := by
              refine Prod.ext (show r.1 = _ from hu.symm) ?_
              apply Fin.ext
              simp only [lastStep, Fin.val_rev]
              change (r.2 : ℕ) = L + 1 - 1 - 1
              simp only [near, Fin.val_last] at hnear
              have := r.2.isLt
              omega
            subst r
            exact Or.inl ⟨⟨(C.x f, C.q1 f), C.xq1 f⟩, hq,
              hb.symm.trans (left_gluing C L hL f (lastStep L hL))⟩
  · rintro (⟨e, hq, hw⟩ | ⟨e, hq, hw⟩)
    · have he : site C L (.xEdge e (Fin.last L)) = site C L (.oldQ q) :=
        (xEdge_last_site C L hL e).trans (congrArg (fun q => site C L (.oldQ q)) hq)
      refine ⟨.xEdge e (Fin.last L), .xEdge e (lastStep L hL), he, hw.symm, rfl, ?_⟩
      exact (near_lastStep_last L hL).symm
    · have he : site C L (.zEdge e (Fin.last L)) = site C L (.oldQ q) :=
        (zEdge_last_site C L hL e).trans (congrArg (fun q => site C L (.oldQ q)) hq)
      refine ⟨.zEdge e (Fin.last L), .zEdge e (lastStep L hL), he, hw.symm, rfl, ?_⟩
      exact (near_lastStep_last L hL).symm

end FractionalDimension.Subdivision