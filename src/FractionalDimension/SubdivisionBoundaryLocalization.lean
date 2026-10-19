import FractionalDimension.SubdivisionBoundaryOrthogonality

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

/-- A strict X incidence-edge key has exactly the two appropriate face-side forms. -/
theorem face_eq_xEdge_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (f : F) (p : Grid L) (e : XEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
    site C L (.face f p) = site C L (.xEdge e t) ↔
      (p = (t, 0) ∧ C.x f = e.val.1 ∧ C.q0 f = e.val.2) ∨
      (p = (0, t) ∧ C.x f = e.val.1 ∧ C.q1 f = e.val.2) := by
  rw [site_eq_iff_key_eq]
  change faceKey C L f p.1 p.2 = rawKey C L (.xEdge e t) ↔ _
  simp only [rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte]
  constructor
  · intro hk
    unfold faceKey at hk
    split_ifs at hk with h00 hL0 hLL h0L hv0 huL hvL hu0
    · rcases VertexKey.xEdge.inj hk with ⟨hfx, hfq, hpt⟩
      exact Or.inl ⟨Prod.ext (Fin.ext hpt) (Fin.ext hv0), hfx, hfq⟩
    · rcases VertexKey.xEdge.inj hk with ⟨hfx, hfq, hpt⟩
      exact Or.inr ⟨Prod.ext (Fin.ext hu0) (Fin.ext hpt), hfx, hfq⟩
  · rintro (⟨rfl, hfx, hfq⟩ | ⟨rfl, hfx, hfq⟩)
    · simp [faceKey, ne_of_gt ht0, ne_of_lt htL, hfx, hfq]
    · have hL0 : (0 : ℕ) ≠ L := by omega
      simp [faceKey, ne_of_gt ht0, ne_of_lt htL, hfx, hfq, hL0]

/-- A strict Z incidence-edge key has exactly its right or top face-side form. -/
theorem face_eq_zEdge_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (f : F) (p : Grid L) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
    site C L (.face f p) = site C L (.zEdge e t) ↔
      (p = (Fin.last L, Fin.rev t) ∧ C.z f = e.val.1 ∧ C.q0 f = e.val.2) ∨
      (p = (Fin.rev t, Fin.last L) ∧ C.z f = e.val.1 ∧ C.q1 f = e.val.2) := by
  rw [site_eq_iff_key_eq]
  change faceKey C L f p.1 p.2 = rawKey C L (.zEdge e t) ↔ _
  simp only [rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte]
  have hrev0 : 0 < (Fin.rev t : ℕ) := by simp only [Fin.val_rev]; omega
  have hrevL : (Fin.rev t : ℕ) < L := by simp only [Fin.val_rev]; omega
  have hrevsub : L - (Fin.rev t : ℕ) = (t : ℕ) := by simp only [Fin.val_rev]; omega
  have hL0 : (0 : ℕ) ≠ L := by omega
  constructor
  · intro hk
    unfold faceKey at hk
    split_ifs at hk with h00 hL0' hLL h0L hv0 huL hvL hu0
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
  · rintro (⟨rfl, hfz, hfq⟩ | ⟨rfl, hfz, hfq⟩)
    · simp only [Fin.val_last, faceKey, ne_of_gt hrev0, ne_of_lt hrevL, hL0.symm, and_false, ↓reduceIte, hfz, hfq, hrevsub]
    · simp only [Fin.val_last, faceKey, ne_of_gt hrev0, ne_of_lt hrevL, hL0.symm, and_false, and_true, ↓reduceIte, hfz, hfq, hrevsub]

/-- The image of a strict face-interior point identifies its face and coordinates. -/
theorem interior_site_eq_face_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (f g : F) (p q : Grid L) (hp : StrictInterior p) :
    site C L (.face f p) = site C L (.face g q) ↔ f = g ∧ p = q := by
  constructor
  · intro h
    have hk := (site_eq_iff_key_eq C L _ _).mp h.symm
    rw [show rawKey C L (.face f p) = VertexKey.interior f p.1 p.2 from
      strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2] at hk
    obtain ⟨r, heq, hu, hv, _⟩ := (rawKey_eq_interior_iff C L _ f _ _).mp hk
    have hgf : g = f := by cases heq; rfl
    subst g
    exact ⟨rfl, face_site_injective C L f h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A Z-interior data neighbor represented on an X edge is away from both old endpoints. -/
theorem Zinterior_xEdge_neighbor_strict (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (r q : Grid L) (hr : StrictInterior r)
    (hz : gridLevel r.1 r.2 = 2) (hrq : gridAdj r q) (e : XEdge C)
    (s : Fin (L + 1)) (heq : site C L (.face f q) = site C L (.xEdge e s)) :
    0 < (s : ℕ) ∧ (s : ℕ) < L := by
  obtain ⟨hq0, hq1⟩ := interior_Z_neighbor_lt hodd r q hr hz hrq
  have hn : ¬ ((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) = 0) := by
    obtain ⟨hr0, hr1⟩ := (gridLevel_two_iff _ _).mp hz
    simp only [gridAdj, near, Fin.ext_iff] at hrq
    have := hr.1
    have := hr.2.2.1
    omega
  have hk := (site_eq_iff_key_eq C L _ _).mp heq
  change faceKey C L f q.1 q.2 = rawKey C L (.xEdge e s) at hk
  simp only [faceKey, hn, ne_of_lt hq0, ne_of_lt hq1, false_and, and_false, ↓reduceIte] at hk
  have hs0 : (s : ℕ) ≠ 0 := by
    intro hs
    simp only [rawKey, hs, ↓reduceIte] at hk
    split_ifs at hk
  have hsL : (s : ℕ) ≠ L := by
    intro hs
    simp only [rawKey, hs, ↓reduceIte] at hk
    split_ifs at hk
  have hs := s.isLt
  omega

/-- All physical common neighbors of a strict X edge and a Z interior lie in
that interior's named face and its incident bottom or left side. -/
theorem xEdge_Zinterior_common_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (e : XEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (f : F) (r : Grid L)
    (hr : StrictInterior r) (hz : gridLevel r.1 r.2 = 2) (w : Site C L) :
    (UnitAdj C L (site C L (.xEdge e t)) w ∧
      UnitAdj C L (site C L (.face f r)) w) ↔
      ((C.x f = e.val.1 ∧ C.q0 f = e.val.2) ∧
        ∃ q : Grid L, site C L (.face f q) = w ∧ gridAdj (t, 0) q ∧ gridAdj r q) ∨
      ((C.x f = e.val.1 ∧ C.q1 f = e.val.2) ∧
        ∃ q : Grid L, site C L (.face f q) = w ∧ gridAdj (0, t) q ∧ gridAdj r q) := by
  have hL : 0 < L := by omega
  have hLgt1 : 1 < L := by have := hr.1; have := hr.2.1; omega
  constructor
  · rintro ⟨hxw, hzw⟩
    obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr w).mp hzw
    rcases (xEdge_unitAdj_iff C L hL e t ht0 htL w).mp hxw with h | h | h
    · obtain ⟨s, hts, hs⟩ := h
      have heq := hq.trans hs
      obtain ⟨hs0, hsL⟩ := Zinterior_xEdge_neighbor_strict C L hodd f r q hr hz hrq e s heq
      rcases (face_eq_xEdge_iff C L f q e s hs0 hsL).mp heq with hqside | hqside
      · obtain ⟨rfl, hfx, hfq⟩ := hqside
        exact Or.inl ⟨⟨hfx, hfq⟩, (s, 0), hq, Or.inl ⟨hts, rfl⟩, hrq⟩
      · obtain ⟨rfl, hfx, hfq⟩ := hqside
        exact Or.inr ⟨⟨hfx, hfq⟩, (0, s), hq, Or.inr ⟨rfl, hts⟩, hrq⟩
    · obtain ⟨g, hgx, hgq, hg⟩ := h
      have hp : StrictInterior (t, firstStep L hL) :=
        ⟨ht0, htL, by change 0 < 1; omega, by change 1 < L; exact hLgt1⟩
      obtain ⟨rfl, hpq⟩ := (interior_site_eq_face_iff C L g f _ q hp).mp (hg.symm.trans hq.symm)
      subst q
      exact Or.inl ⟨⟨hgx, hgq⟩, (t, firstStep L hL), hq,
        Or.inr ⟨rfl, Or.inl rfl⟩, hrq⟩
    · obtain ⟨g, hgx, hgq, hg⟩ := h
      have hp : StrictInterior (firstStep L hL, t) :=
        ⟨by change 0 < 1; omega, by change 1 < L; exact hLgt1, ht0, htL⟩
      obtain ⟨rfl, hpq⟩ := (interior_site_eq_face_iff C L g f _ q hp).mp (hg.symm.trans hq.symm)
      subst q
      exact Or.inr ⟨⟨hgx, hgq⟩, (firstStep L hL, t), hq,
        Or.inl ⟨Or.inl rfl, rfl⟩, hrq⟩
  · rintro (⟨⟨hfx, hfq⟩, q, hq, hpq, hrq⟩ | ⟨⟨hfx, hfq⟩, q, hq, hpq, hrq⟩)
    · have hb := (face_eq_xEdge_iff C L f (t, 0) e t ht0 htL).mpr (Or.inl ⟨rfl, hfx, hfq⟩)
      refine ⟨?_, (interior_unitAdj_iff C L f r hr w).mpr ⟨q, hq, hrq⟩⟩
      rw [← hb]
      exact ⟨.face f (t, 0), .face f q, rfl, hq, rfl, hpq⟩
    · have hb := (face_eq_xEdge_iff C L f (0, t) e t ht0 htL).mpr (Or.inr ⟨rfl, hfx, hfq⟩)
      refine ⟨?_, (interior_unitAdj_iff C L f r hr w).mpr ⟨q, hq, hrq⟩⟩
      rw [← hb]
      exact ⟨.face f (0, t), .face f q, rfl, hq, rfl, hpq⟩
/-- Reversing both coordinates of one incidence chain preserves unit distance. -/
theorem boundaryLocalization_near_rev {L : ℕ} (t s : Fin (L + 1)) (h : near t s) : near (Fin.rev t) (Fin.rev s) := by
  simp only [near, Fin.val_rev] at h ⊢
  have := t.isLt
  have := s.isLt
  omega

/-- An X-interior data neighbor represented on a Z edge is away from both old endpoints. -/
theorem Xinterior_zEdge_neighbor_strict (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (r q : Grid L) (hr : StrictInterior r)
    (hx : gridLevel r.1 r.2 = 0) (hrq : gridAdj r q) (e : ZEdge C)
    (s : Fin (L + 1)) (heq : site C L (.face f q) = site C L (.zEdge e s)) :
    0 < (s : ℕ) ∧ (s : ℕ) < L := by
  obtain ⟨hq0, hq1⟩ := interior_X_neighbor_positive r q hr hx hrq
  have hn : ¬ ((q.1 : ℕ) = L ∧ (q.2 : ℕ) = L) := by
    obtain ⟨hr0, hr1⟩ := (gridLevel_zero_iff _ _).mp hx
    simp only [gridAdj, near, Fin.ext_iff] at hrq
    have := hr.2.1
    have := hr.2.2.2
    omega
  have hk := (site_eq_iff_key_eq C L _ _).mp heq
  change faceKey C L f q.1 q.2 = rawKey C L (.zEdge e s) at hk
  simp only [faceKey, hn, ne_of_gt hq0, ne_of_gt hq1, false_and, and_false, ↓reduceIte] at hk
  have hs0 : (s : ℕ) ≠ 0 := by
    intro hs
    simp only [rawKey, hs, ↓reduceIte] at hk
    split_ifs at hk
  have hsL : (s : ℕ) ≠ L := by
    intro hs
    simp only [rawKey, hs, ↓reduceIte] at hk
    split_ifs at hk
  have hs := s.isLt
  omega

/-- All physical common neighbors of a strict Z edge and an X interior lie in
that interior's named face and its incident right or top side. -/
theorem zEdge_Xinterior_common_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (f : F) (r : Grid L)
    (hr : StrictInterior r) (hx : gridLevel r.1 r.2 = 0) (w : Site C L) :
    (UnitAdj C L (site C L (.zEdge e t)) w ∧
      UnitAdj C L (site C L (.face f r)) w) ↔
      ((C.z f = e.val.1 ∧ C.q0 f = e.val.2) ∧
        ∃ q : Grid L, site C L (.face f q) = w ∧
          gridAdj (Fin.last L, Fin.rev t) q ∧ gridAdj r q) ∨
      ((C.z f = e.val.1 ∧ C.q1 f = e.val.2) ∧
        ∃ q : Grid L, site C L (.face f q) = w ∧
          gridAdj (Fin.rev t, Fin.last L) q ∧ gridAdj r q) := by
  have hL : 0 < L := by omega
  have hLgt1 : 1 < L := by have := hr.1; have := hr.2.1; omega
  constructor
  · rintro ⟨hzw, hxw⟩
    obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr w).mp hxw
    rcases (zEdge_unitAdj_iff C L hL e t ht0 htL w).mp hzw with h | h | h
    · obtain ⟨s, hts, hs⟩ := h
      have heq := hq.trans hs
      obtain ⟨hs0, hsL⟩ := Xinterior_zEdge_neighbor_strict C L hodd f r q hr hx hrq e s heq
      rcases (face_eq_zEdge_iff C L f q e s hs0 hsL).mp heq with hqside | hqside
      · obtain ⟨rfl, hfz, hfq⟩ := hqside
        exact Or.inl ⟨⟨hfz, hfq⟩, (Fin.last L, Fin.rev s), hq,
          Or.inr ⟨rfl, boundaryLocalization_near_rev t s hts⟩, hrq⟩
      · obtain ⟨rfl, hfz, hfq⟩ := hqside
        exact Or.inr ⟨⟨hfz, hfq⟩, (Fin.rev s, Fin.last L), hq,
          Or.inl ⟨boundaryLocalization_near_rev t s hts, rfl⟩, hrq⟩
    · obtain ⟨g, hgz, hgq, hg⟩ := h
      have hp : StrictInterior (Fin.rev (firstStep L hL), Fin.rev t) := by
        simp only [StrictInterior, Fin.val_rev]
        change 0 < L + 1 - 1 - 1 ∧ L + 1 - 1 - 1 < L ∧ _
        omega
      obtain ⟨rfl, hpq⟩ := (interior_site_eq_face_iff C L g f _ q hp).mp (hg.symm.trans hq.symm)
      subst q
      have hnear : near (Fin.last L) (Fin.rev (firstStep L hL)) := by
        simp only [near, Fin.val_last, Fin.val_rev]
        change L + 1 = L + 1 - 1 - 1 ∨ L + 1 - 1 - 1 + 1 = L
        omega
      exact Or.inl ⟨⟨hgz, hgq⟩, (Fin.rev (firstStep L hL), Fin.rev t), hq,
        Or.inl ⟨hnear, rfl⟩, hrq⟩
    · obtain ⟨g, hgz, hgq, hg⟩ := h
      have hp : StrictInterior (Fin.rev t, Fin.rev (firstStep L hL)) := by
        simp only [StrictInterior, Fin.val_rev]
        change _ ∧ _ ∧ 0 < L + 1 - 1 - 1 ∧ L + 1 - 1 - 1 < L
        omega
      obtain ⟨rfl, hpq⟩ := (interior_site_eq_face_iff C L g f _ q hp).mp (hg.symm.trans hq.symm)
      subst q
      have hnear : near (Fin.last L) (Fin.rev (firstStep L hL)) := by
        simp only [near, Fin.val_last, Fin.val_rev]
        change L + 1 = L + 1 - 1 - 1 ∨ L + 1 - 1 - 1 + 1 = L
        omega
      exact Or.inr ⟨⟨hgz, hgq⟩, (Fin.rev t, Fin.rev (firstStep L hL)), hq,
        Or.inr ⟨rfl, hnear⟩, hrq⟩
  · rintro (⟨⟨hfz, hfq⟩, q, hq, hpq, hrq⟩ | ⟨⟨hfz, hfq⟩, q, hq, hpq, hrq⟩)
    · have hb := (face_eq_zEdge_iff C L f (Fin.last L, Fin.rev t) e t ht0 htL).mpr
        (Or.inl ⟨rfl, hfz, hfq⟩)
      refine ⟨?_, (interior_unitAdj_iff C L f r hr w).mpr ⟨q, hq, hrq⟩⟩
      rw [← hb]
      exact ⟨.face f (Fin.last L, Fin.rev t), .face f q, rfl, hq, rfl, hpq⟩
    · have hb := (face_eq_zEdge_iff C L f (Fin.rev t, Fin.last L) e t ht0 htL).mpr
        (Or.inr ⟨rfl, hfz, hfq⟩)
      refine ⟨?_, (interior_unitAdj_iff C L f r hr w).mpr ⟨q, hq, hrq⟩⟩
      rw [← hb]
      exact ⟨.face f (Fin.rev t, Fin.last L), .face f q, rfl, hq, rfl, hpq⟩
end FractionalDimension.Subdivision
