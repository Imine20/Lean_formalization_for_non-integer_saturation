import FractionalDimension.SubdivisionNormalForms

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

def firstStep (L : ℕ) (hL : 0 < L) : Fin (L + 1) := ⟨1, by omega⟩

/-- An old X check touches precisely the first data point of each original
X-Q incidence edge, including incidences represented by many faces. -/
theorem oldX_unitAdj_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (x : X) (w : Site C L) :
    UnitAdj C L (site C L (.oldX x)) w ↔
      ∃ e : XEdge C, e.val.1 = x ∧ w = site C L (.xEdge e (firstStep L hL)) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hk := (site_eq_iff_key_eq C L a (.oldX x)).mp ha
    change rawKey C L a = VertexKey.oldX x at hk
    cases a with
    | oldX y => cases b <;> cases hab
    | oldQ q => cases b <;> cases hab
    | oldZ z => cases b <;> cases hab
    | xEdge e t =>
      by_cases ht0 : (t : ℕ) = 0
      · simp only [rawKey, ht0, ↓reduceIte, VertexKey.oldX.injEq] at hk
        cases b with
        | oldX y => cases hab
        | oldQ q => cases hab
        | oldZ z => cases hab
        | zEdge e' s => cases hab
        | face f p => cases hab
        | xEdge e' s =>
          rcases hab with ⟨rfl, hts⟩
          have hs : s = firstStep L hL := by
            apply Fin.ext
            unfold near at hts
            change (s : ℕ) = 1
            omega
          subst s
          exact ⟨e, hk, hb.symm⟩
      · dsimp only [rawKey] at hk
        split_ifs at hk
    | zEdge e t =>
      dsimp only [rawKey] at hk
      split_ifs at hk
    | face f p =>
      change faceKey C L f p.1 p.2 = VertexKey.oldX x at hk
      have hcorner : p = (0, 0) ∧ C.x f = x := by
        unfold faceKey at hk
        split_ifs at hk with h00
        rcases h00 with ⟨hu, hv⟩
        exact ⟨Prod.ext (Fin.ext hu) (Fin.ext hv), VertexKey.oldX.inj hk⟩
      rcases hcorner with ⟨rfl, hfx⟩
      cases b with
      | oldX y => cases hab
      | oldQ q => cases hab
      | oldZ z => cases hab
      | xEdge e s => cases hab
      | zEdge e s => cases hab
      | face g q =>
        rcases hab with ⟨rfl, hgrid⟩
        rcases hgrid with ⟨hn, hq2⟩ | ⟨hq1, hn⟩
        · have hq : q = (firstStep L hL, 0) := by
            apply Prod.ext
            · apply Fin.ext
              unfold near at hn
              simp only [Fin.val_zero, zero_add] at hn
              change (q.1 : ℕ) = 1
              omega
            · exact hq2.symm
          subst q
          rw [bottom_gluing C L hL] at hb
          exact ⟨⟨(C.x f, C.q0 f), C.xq0 f⟩, hfx, hb.symm⟩
        · have hq : q = (0, firstStep L hL) := by
            apply Prod.ext
            · exact hq1.symm
            · apply Fin.ext
              unfold near at hn
              simp only [Fin.val_zero, zero_add] at hn
              change (q.2 : ℕ) = 1
              omega
          subst q
          rw [left_gluing C L hL] at hb
          exact ⟨⟨(C.x f, C.q1 f), C.xq1 f⟩, hfx, hb.symm⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨.xEdge e 0, .xEdge e (firstStep L hL), ?_, rfl, ?_⟩
    · apply (site_eq_iff_key_eq C L _ _).mpr
      simp [rawKey, he]
    · exact ⟨rfl, Or.inl rfl⟩

/-- The symmetric old Z check has the same canonical first-step description. -/
theorem oldZ_unitAdj_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (z : Z) (w : Site C L) :
    UnitAdj C L (site C L (.oldZ z)) w ↔
      ∃ e : ZEdge C, e.val.1 = z ∧ w = site C L (.zEdge e (firstStep L hL)) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hk := (site_eq_iff_key_eq C L a (.oldZ z)).mp ha
    change rawKey C L a = VertexKey.oldZ z at hk
    cases a with
    | oldX y => cases b <;> cases hab
    | oldQ q => cases b <;> cases hab
    | oldZ y => cases b <;> cases hab
    | xEdge e t =>
      dsimp only [rawKey] at hk
      split_ifs at hk
    | zEdge e t =>
      by_cases ht0 : (t : ℕ) = 0
      · simp only [rawKey, ht0, ↓reduceIte, VertexKey.oldZ.injEq] at hk
        cases b with
        | oldX y => cases hab
        | oldQ q => cases hab
        | oldZ y => cases hab
        | xEdge e' s => cases hab
        | face f p => cases hab
        | zEdge e' s =>
          rcases hab with ⟨rfl, hts⟩
          have hs : s = firstStep L hL := by
            apply Fin.ext
            unfold near at hts
            change (s : ℕ) = 1
            omega
          subst s
          exact ⟨e, hk, hb.symm⟩
      · dsimp only [rawKey] at hk
        split_ifs at hk
    | face f p =>
      change faceKey C L f p.1 p.2 = VertexKey.oldZ z at hk
      have hcorner : p = (Fin.last L, Fin.last L) ∧ C.z f = z := by
        unfold faceKey at hk
        split_ifs at hk with h00 hL0 hLL
        rcases hLL with ⟨hu, hv⟩
        exact ⟨Prod.ext (Fin.ext hu) (Fin.ext hv), VertexKey.oldZ.inj hk⟩
      rcases hcorner with ⟨rfl, hfz⟩
      cases b with
      | oldX y => cases hab
      | oldQ q => cases hab
      | oldZ y => cases hab
      | xEdge e s => cases hab
      | zEdge e s => cases hab
      | face g q =>
        rcases hab with ⟨rfl, hgrid⟩
        rcases hgrid with ⟨hn, hq2⟩ | ⟨hq1, hn⟩
        · have hq : q = (Fin.rev (firstStep L hL), Fin.last L) := by
            apply Prod.ext
            · apply Fin.ext
              unfold near at hn
              simp only [Fin.val_last] at hn
              simp only [Fin.val_rev, firstStep]
              have hqBound := q.1.isLt
              omega
            · exact hq2.symm
          subst q
          rw [top_gluing C L hL] at hb
          simpa only [Fin.rev_rev] using
            (show ∃ e : ZEdge C, e.val.1 = z ∧
              w = site C L (.zEdge e (Fin.rev (Fin.rev (firstStep L hL)))) from
                ⟨⟨(C.z f, C.q1 f), C.zq1 f⟩, hfz, hb.symm⟩)
        · have hq : q = (Fin.last L, Fin.rev (firstStep L hL)) := by
            apply Prod.ext
            · exact hq1.symm
            · apply Fin.ext
              unfold near at hn
              simp only [Fin.val_last] at hn
              simp only [Fin.val_rev, firstStep]
              have hqBound := q.2.isLt
              omega
          subst q
          rw [right_gluing C L hL] at hb
          simpa only [Fin.rev_rev] using
            (show ∃ e : ZEdge C, e.val.1 = z ∧
              w = site C L (.zEdge e (Fin.rev (Fin.rev (firstStep L hL)))) from
                ⟨⟨(C.z f, C.q0 f), C.zq0 f⟩, hfz, hb.symm⟩)
  · rintro ⟨e, he, rfl⟩
    refine ⟨.zEdge e 0, .zEdge e (firstStep L hL), ?_, rfl, ?_⟩
    · apply (site_eq_iff_key_eq C L _ _).mpr
      simp [rawKey, he]
    · exact ⟨rfl, Or.inl rfl⟩

end FractionalDimension.Subdivision
