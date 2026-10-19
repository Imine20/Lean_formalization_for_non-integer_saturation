import FractionalDimension.SubdivisionBoundaryNeighbors

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

/-- A strict X-edge point has its two edge-chain neighbors and one inward
neighbor for each incident named face, with shared edge copies deduplicated. -/
theorem xEdge_unitAdj_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (w : Site C L) :
    UnitAdj C L (site C L (.xEdge e t)) w ↔
      (∃ s : Fin (L + 1), near t s ∧ w = site C L (.xEdge e s)) ∨
      (∃ f : F, C.x f = e.val.1 ∧ C.q0 f = e.val.2 ∧
        w = site C L (.face f (t, firstStep L hL))) ∨
      (∃ f : F, C.x f = e.val.1 ∧ C.q1 f = e.val.2 ∧
        w = site C L (.face f (firstStep L hL, t))) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hk := (site_eq_iff_key_eq C L a (.xEdge e t)).mp ha
    change rawKey C L a =
      (if (t : ℕ) = 0 then VertexKey.oldX e.val.1 else
       if (t : ℕ) = L then VertexKey.oldQ e.val.2 else
       VertexKey.xEdge e.val.1 e.val.2 t) at hk
    simp only [ne_of_gt ht0, ne_of_lt htL, ↓reduceIte] at hk
    cases a with
    | oldX x => cases hk
    | oldQ q => cases hk
    | oldZ z => cases hk
    | zEdge e' s =>
      dsimp only [rawKey] at hk
      split_ifs at hk
    | xEdge e' r =>
      dsimp only [rawKey] at hk
      split_ifs at hk
      rcases VertexKey.xEdge.inj hk with ⟨hex, heq, hrt⟩
      have he : e' = e := Subtype.ext (Prod.ext hex heq)
      have hr : r = t := Fin.ext hrt
      subst e'
      subst r
      cases b with
      | oldX x => cases hab
      | oldQ q => cases hab
      | oldZ z => cases hab
      | zEdge e' s => cases hab
      | face f p => cases hab
      | xEdge e' s =>
        rcases hab with ⟨rfl, hts⟩
        exact Or.inl ⟨s, hts, hb.symm⟩
    | face f p =>
      change faceKey C L f p.1 p.2 = VertexKey.xEdge e.val.1 e.val.2 t at hk
      have hside :
          (p = (t, 0) ∧ C.x f = e.val.1 ∧ C.q0 f = e.val.2) ∨
          (p = (0, t) ∧ C.x f = e.val.1 ∧ C.q1 f = e.val.2) := by
        unfold faceKey at hk
        split_ifs at hk with h00 hL0 hLL h0L hv0 huL hvL hu0
        · rcases VertexKey.xEdge.inj hk with ⟨hfx, hfq, hpt⟩
          exact Or.inl ⟨Prod.ext (Fin.ext hpt) (Fin.ext hv0), hfx, hfq⟩
        · rcases VertexKey.xEdge.inj hk with ⟨hfx, hfq, hpt⟩
          exact Or.inr ⟨Prod.ext (Fin.ext hu0) (Fin.ext hpt), hfx, hfq⟩
      cases b with
      | oldX x => cases hab
      | oldQ q => cases hab
      | oldZ z => cases hab
      | xEdge e' s => cases hab
      | zEdge e' s => cases hab
      | face g q =>
        rcases hab with ⟨rfl, hgrid⟩
        rcases hside with ⟨rfl, hfx, hfq⟩ | ⟨rfl, hfx, hfq⟩
        · have he : (⟨(C.x f, C.q0 f), C.xq0 f⟩ : XEdge C) = e :=
            Subtype.ext (Prod.ext hfx hfq)
          rcases hgrid with ⟨hn, hq2⟩ | ⟨hq1, hn⟩
          · have hq : q = (q.1, 0) := Prod.ext rfl hq2.symm
            rw [hq, bottom_gluing C L hL, he] at hb
            exact Or.inl ⟨q.1, hn, hb.symm⟩
          · have hq : q = (t, firstStep L hL) := by
              apply Prod.ext
              · exact hq1.symm
              · apply Fin.ext
                unfold near at hn
                simp only [Fin.val_zero, zero_add] at hn
                change (q.2 : ℕ) = 1
                omega
            rw [hq] at hb
            exact Or.inr (Or.inl ⟨f, hfx, hfq, hb.symm⟩)
        · have he : (⟨(C.x f, C.q1 f), C.xq1 f⟩ : XEdge C) = e :=
            Subtype.ext (Prod.ext hfx hfq)
          rcases hgrid with ⟨hn, hq2⟩ | ⟨hq1, hn⟩
          · have hq : q = (firstStep L hL, t) := by
              apply Prod.ext
              · apply Fin.ext
                unfold near at hn
                simp only [Fin.val_zero, zero_add] at hn
                change (q.1 : ℕ) = 1
                omega
              · exact hq2.symm
            rw [hq] at hb
            exact Or.inr (Or.inr ⟨f, hfx, hfq, hb.symm⟩)
          · have hq : q = (0, q.2) := Prod.ext hq1.symm rfl
            rw [hq, left_gluing C L hL, he] at hb
            exact Or.inl ⟨q.2, hn, hb.symm⟩
  · rintro (⟨s, hts, rfl⟩ | ⟨f, hfx, hfq, rfl⟩ | ⟨f, hfx, hfq, rfl⟩)
    · exact ⟨.xEdge e t, .xEdge e s, rfl, rfl, rfl, hts⟩
    · have he : (⟨(C.x f, C.q0 f), C.xq0 f⟩ : XEdge C) = e :=
        Subtype.ext (Prod.ext hfx hfq)
      refine ⟨.face f (t, 0), .face f (t, firstStep L hL), ?_, rfl, ?_⟩
      · rw [bottom_gluing C L hL, he]
      · exact ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · have he : (⟨(C.x f, C.q1 f), C.xq1 f⟩ : XEdge C) = e :=
        Subtype.ext (Prod.ext hfx hfq)
      refine ⟨.face f (0, t), .face f (firstStep L hL, t), ?_, rfl, ?_⟩
      · rw [left_gluing C L hL, he]
      · exact ⟨rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩


/-- The dual strict Z-edge neighbor formula uses the same endpoint orientation;
its inward face coordinates are reflected from the far sides. -/
theorem zEdge_unitAdj_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (w : Site C L) :
    UnitAdj C L (site C L (.zEdge e t)) w ↔
      (∃ s : Fin (L + 1), near t s ∧ w = site C L (.zEdge e s)) ∨
      (∃ f : F, C.z f = e.val.1 ∧ C.q0 f = e.val.2 ∧
        w = site C L (.face f (Fin.rev (firstStep L hL), Fin.rev t))) ∨
      (∃ f : F, C.z f = e.val.1 ∧ C.q1 f = e.val.2 ∧
        w = site C L (.face f (Fin.rev t, Fin.rev (firstStep L hL)))) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hk := (site_eq_iff_key_eq C L a (.zEdge e t)).mp ha
    change rawKey C L a =
      (if (t : ℕ) = 0 then VertexKey.oldZ e.val.1 else
       if (t : ℕ) = L then VertexKey.oldQ e.val.2 else
       VertexKey.zEdge e.val.1 e.val.2 t) at hk
    simp only [ne_of_gt ht0, ne_of_lt htL, ↓reduceIte] at hk
    cases a with
    | oldX x => cases hk
    | oldQ q => cases hk
    | oldZ z => cases hk
    | xEdge e' s =>
      dsimp only [rawKey] at hk
      split_ifs at hk
    | zEdge e' r =>
      dsimp only [rawKey] at hk
      split_ifs at hk
      rcases VertexKey.zEdge.inj hk with ⟨hez, heq, hrt⟩
      have he : e' = e := Subtype.ext (Prod.ext hez heq)
      have hr : r = t := Fin.ext hrt
      subst e'
      subst r
      cases b with
      | oldX x => cases hab
      | oldQ q => cases hab
      | oldZ z => cases hab
      | xEdge e' s => cases hab
      | face f p => cases hab
      | zEdge e' s =>
        rcases hab with ⟨rfl, hts⟩
        exact Or.inl ⟨s, hts, hb.symm⟩
    | face f p =>
      change faceKey C L f p.1 p.2 = VertexKey.zEdge e.val.1 e.val.2 t at hk
      have hside :
          (p = (Fin.last L, Fin.rev t) ∧ C.z f = e.val.1 ∧ C.q0 f = e.val.2) ∨
          (p = (Fin.rev t, Fin.last L) ∧ C.z f = e.val.1 ∧ C.q1 f = e.val.2) := by
        unfold faceKey at hk
        split_ifs at hk with h00 hL0 hLL h0L hv0 huL hvL hu0
        · rcases VertexKey.zEdge.inj hk with ⟨hfz, hfq, hpt⟩
          have hpv : p.2 = Fin.rev t := by
            apply Fin.ext
            simp only [Fin.val_rev]
            have hb := p.2.isLt
            omega
          exact Or.inl ⟨Prod.ext (Fin.ext huL) hpv, hfz, hfq⟩
        · rcases VertexKey.zEdge.inj hk with ⟨hfz, hfq, hpt⟩
          have hpu : p.1 = Fin.rev t := by
            apply Fin.ext
            simp only [Fin.val_rev]
            have hb := p.1.isLt
            omega
          exact Or.inr ⟨Prod.ext hpu (Fin.ext hvL), hfz, hfq⟩
      cases b with
      | oldX x => cases hab
      | oldQ q => cases hab
      | oldZ z => cases hab
      | xEdge e' s => cases hab
      | zEdge e' s => cases hab
      | face g q =>
        rcases hab with ⟨rfl, hgrid⟩
        rcases hside with ⟨rfl, hfz, hfq⟩ | ⟨rfl, hfz, hfq⟩
        · have he : (⟨(C.z f, C.q0 f), C.zq0 f⟩ : ZEdge C) = e :=
            Subtype.ext (Prod.ext hfz hfq)
          rcases hgrid with ⟨hn, hq2⟩ | ⟨hq1, hn⟩
          · have hq : q = (Fin.rev (firstStep L hL), Fin.rev t) := by
              apply Prod.ext
              · apply Fin.ext
                unfold near at hn
                simp only [Fin.val_last] at hn
                change (q.1 : ℕ) = L - 1
                have hb := q.1.isLt
                omega
              · exact hq2.symm
            rw [hq] at hb
            exact Or.inr (Or.inl ⟨f, hfz, hfq, hb.symm⟩)
          · have hq : q = (Fin.last L, q.2) := Prod.ext hq1.symm rfl
            rw [hq, right_gluing C L hL, he] at hb
            have hnear : near t (Fin.rev q.2) := by
              unfold near at hn ⊢
              simp only [Fin.val_rev] at hn ⊢
              have htBound := t.isLt
              have hqBound := q.2.isLt
              omega
            exact Or.inl ⟨Fin.rev q.2, hnear, hb.symm⟩
        · have he : (⟨(C.z f, C.q1 f), C.zq1 f⟩ : ZEdge C) = e :=
            Subtype.ext (Prod.ext hfz hfq)
          rcases hgrid with ⟨hn, hq2⟩ | ⟨hq1, hn⟩
          · have hq : q = (q.1, Fin.last L) := Prod.ext rfl hq2.symm
            rw [hq, top_gluing C L hL, he] at hb
            have hnear : near t (Fin.rev q.1) := by
              unfold near at hn ⊢
              simp only [Fin.val_rev] at hn ⊢
              have htBound := t.isLt
              have hqBound := q.1.isLt
              omega
            exact Or.inl ⟨Fin.rev q.1, hnear, hb.symm⟩
          · have hq : q = (Fin.rev t, Fin.rev (firstStep L hL)) := by
              apply Prod.ext
              · exact hq1.symm
              · apply Fin.ext
                unfold near at hn
                simp only [Fin.val_last] at hn
                change (q.2 : ℕ) = L - 1
                have hb := q.2.isLt
                omega
            rw [hq] at hb
            exact Or.inr (Or.inr ⟨f, hfz, hfq, hb.symm⟩)
  · rintro (⟨s, hts, rfl⟩ | ⟨f, hfz, hfq, rfl⟩ | ⟨f, hfz, hfq, rfl⟩)
    · exact ⟨.zEdge e t, .zEdge e s, rfl, rfl, rfl, hts⟩
    · have he : (⟨(C.z f, C.q0 f), C.zq0 f⟩ : ZEdge C) = e :=
        Subtype.ext (Prod.ext hfz hfq)
      have hn : near (Fin.last L : Fin (L + 1)) (Fin.rev (firstStep L hL)) := by
        unfold near
        right
        change L - 1 + 1 = L
        omega
      refine ⟨.face f (Fin.last L, Fin.rev t),
        .face f (Fin.rev (firstStep L hL), Fin.rev t), ?_, rfl, ?_⟩
      · rw [right_gluing C L hL, he, Fin.rev_rev]
      · exact ⟨rfl, Or.inl ⟨hn, rfl⟩⟩
    · have he : (⟨(C.z f, C.q1 f), C.zq1 f⟩ : ZEdge C) = e :=
        Subtype.ext (Prod.ext hfz hfq)
      have hn : near (Fin.last L : Fin (L + 1)) (Fin.rev (firstStep L hL)) := by
        unfold near
        right
        change L - 1 + 1 = L
        omega
      refine ⟨.face f (Fin.rev t, Fin.last L),
        .face f (Fin.rev t, Fin.rev (firstStep L hL)), ?_, rfl, ?_⟩
      · rw [top_gluing C L hL, he, Fin.rev_rev]
      · exact ⟨rfl, Or.inr ⟨rfl, hn⟩⟩

end FractionalDimension.Subdivision
