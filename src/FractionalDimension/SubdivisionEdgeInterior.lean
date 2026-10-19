import FractionalDimension.SubdivisionBoundaryLocalization

/-!
# Physical edge/interior commutation

A strict incidence-edge check and an opposite-type face interior have common
data exactly in one of that named face's two incident sides. The sides are
exclusive by the distinct original qubit corners; the actual quotient embeds
each full face grid, so common-support cardinalities are transferred exactly.
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

open scoped Classical

section FiniteEdgeInterior
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Exact transfer from a proved same-face description to physical common data. -/
theorem commonData_card_eq_gridCommon_of_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x z : Site C L) (f : F) (p r : Grid L)
    (hx : gridLevel p.1 p.2 = 0)
    (h : ∀ w : QSite C L,
      (UnitAdj C L x w.val ∧ UnitAdj C L z w.val) ↔
        ∃ q : Grid L, site C L (.face f q) = w.val ∧ gridAdj p q ∧ gridAdj r q) :
    (commonData C L x z).card = (gridCommon p r).card := by
  classical
  symm
  refine Finset.card_bij (fun q hq =>
    (⟨site C L (.face f q), (level_face_site C L hodd f q).trans
      (gridAdj_zero_level_one p q hx (Finset.mem_filter.mp hq).2.1)⟩ : QSite C L)) ?_ ?_ ?_
  · intro q hq
    have hqr : gridAdj p q ∧ gridAdj r q := (Finset.mem_filter.mp hq).2
    apply (mem_commonData C L x z _).mpr
    exact (h _).mpr ⟨q, rfl, hqr.1, hqr.2⟩
  · intro q hq s hs heq
    exact face_site_injective C L f (congrArg (fun w : QSite C L => w.val) heq)
  · intro w hw
    obtain ⟨q, hq, hpq, hrq⟩ := (h w).mp ((mem_commonData C L x z w).mp hw)
    have hqm : q ∈ gridCommon p r := by simp [gridCommon, hpq, hrq]
    exact ⟨q, hqm, Subtype.ext hq⟩

/-- An X/Z grid description gives zero or two deduplicated physical qubits. -/
theorem commonData_card_zero_or_two_of_grid (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x z : Site C L) (f : F) (p r : Grid L)
    (hx : gridLevel p.1 p.2 = 0) (hz : gridLevel r.1 r.2 = 2)
    (h : ∀ w : QSite C L,
      (UnitAdj C L x w.val ∧ UnitAdj C L z w.val) ↔
        ∃ q : Grid L, site C L (.face f q) = w.val ∧ gridAdj p q ∧ gridAdj r q) :
    (commonData C L x z).card = 0 ∨ (commonData C L x z).card = 2 := by
  rw [commonData_card_eq_gridCommon_of_iff C L hodd x z f p r hx h]
  obtain ⟨hp0, hp1⟩ := (gridLevel_zero_iff _ _).mp hx
  obtain ⟨hr0, hr1⟩ := (gridLevel_two_iff _ _).mp hz
  apply gridCommon_card_eq_zero_or_two
  · intro heq
    have hv := congrArg (fun t : Fin (L + 1) => t.val % 2) heq
    omega
  · intro heq
    have hv := congrArg (fun t : Fin (L + 1) => t.val % 2) heq
    omega

/-- A strict X-edge check and a Z interior have exactly zero or two common qubits. -/
theorem xEdge_Zinterior_commonData_card_zero_or_two (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (e : XEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (hteven : (t : ℕ) % 2 = 0)
    (f : F) (r : Grid L) (hr : StrictInterior r) (hz : gridLevel r.1 r.2 = 2) :
    (commonData C L (site C L (.xEdge e t)) (site C L (.face f r))).card = 0 ∨
      (commonData C L (site C L (.xEdge e t)) (site C L (.face f r))).card = 2 := by
  classical
  by_cases h0 : C.x f = e.val.1 ∧ C.q0 f = e.val.2
  · have hq1 : C.q1 f ≠ e.val.2 := by
      intro hq
      exact C.q_ne f (h0.2.trans hq.symm)
    apply commonData_card_zero_or_two_of_grid C L hodd _ _ f (t, 0) r
      (by simp [gridLevel, hteven]) hz
    intro w
    rw [xEdge_Zinterior_common_iff C L hodd e t ht0 htL f r hr hz]
    simp only [h0.1, h0.2, hq1, true_and, false_and, or_false]
  · by_cases h1 : C.x f = e.val.1 ∧ C.q1 f = e.val.2
    · have hq0 : C.q0 f ≠ e.val.2 := fun hq => h0 ⟨h1.1, hq⟩
      apply commonData_card_zero_or_two_of_grid C L hodd _ _ f (0, t) r
        (by simp [gridLevel, hteven]) hz
      intro w
      rw [xEdge_Zinterior_common_iff C L hodd e t ht0 htL f r hr hz]
      simp only [h1.1, h1.2, hq0, true_and, false_and, false_or]
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have he := (xEdge_Zinterior_common_iff C L hodd e t ht0 htL f r hr hz w.val).mp
        ((mem_commonData C L _ _ w).mp hw)
      rcases he with ⟨he, _⟩ | ⟨he, _⟩
      · exact h0 he
      · exact h1 he

/-- The dual strict Z-edge versus X-interior support also has size zero or two. -/
theorem zEdge_Xinterior_commonData_card_zero_or_two (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (hteven : (t : ℕ) % 2 = 0)
    (f : F) (r : Grid L) (hr : StrictInterior r) (hx : gridLevel r.1 r.2 = 0) :
    (commonData C L (site C L (.zEdge e t)) (site C L (.face f r))).card = 0 ∨
      (commonData C L (site C L (.zEdge e t)) (site C L (.face f r))).card = 2 := by
  classical
  have hrev : (L - (t : ℕ)) % 2 = 1 := by omega
  by_cases h0 : C.z f = e.val.1 ∧ C.q0 f = e.val.2
  · have hq1 : C.q1 f ≠ e.val.2 := by
      intro hq
      exact C.q_ne f (h0.2.trans hq.symm)
    apply commonData_card_zero_or_two_of_grid C L hodd _ _ f r (Fin.last L, Fin.rev t)
      hx (by simp [gridLevel, hodd, hrev])
    intro w
    rw [zEdge_Xinterior_common_iff C L hodd e t ht0 htL f r hr hx]
    simp only [h0.1, h0.2, hq1, true_and, false_and, or_false]
    constructor
    · rintro ⟨q, hq, hpq, hrq⟩
      exact ⟨q, hq, hrq, hpq⟩
    · rintro ⟨q, hq, hrq, hpq⟩
      exact ⟨q, hq, hpq, hrq⟩
  · by_cases h1 : C.z f = e.val.1 ∧ C.q1 f = e.val.2
    · have hq0 : C.q0 f ≠ e.val.2 := fun hq => h0 ⟨h1.1, hq⟩
      apply commonData_card_zero_or_two_of_grid C L hodd _ _ f r (Fin.rev t, Fin.last L)
        hx (by simp [gridLevel, hodd, hrev])
      intro w
      rw [zEdge_Xinterior_common_iff C L hodd e t ht0 htL f r hr hx]
      simp only [h1.1, h1.2, hq0, true_and, false_and, false_or]
      constructor
      · rintro ⟨q, hq, hpq, hrq⟩
        exact ⟨q, hq, hrq, hpq⟩
      · rintro ⟨q, hq, hrq, hpq⟩
        exact ⟨q, hq, hpq, hrq⟩
    · left
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have he := (zEdge_Xinterior_common_iff C L hodd e t ht0 htL f r hr hx w.val).mp
        ((mem_commonData C L _ _ w).mp hw)
      rcases he with ⟨he, _⟩ | ⟨he, _⟩
      · exact h0 he
      · exact h1 he

/-- Direct actual matrix orthogonality for a strict X-edge check and Z interior. -/
theorem xEdge_Zinterior_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x : XSite C L) (z : ZSite C L) (e : XEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (f : F) (r : Grid L) (hr : StrictInterior r)
    (hxe : x.val = site C L (.xEdge e t)) (hzr : z.val = site C L (.face f r)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  have hteven : (t : ℕ) % 2 = 0 := by
    have hx := x.property
    rw [hxe, level_site] at hx
    simp only [rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hx
    by_contra hp
    simp [hp] at hx
  have hz : gridLevel r.1 r.2 = 2 := by
    rw [← level_face_site C L hodd f r, ← hzr]
    exact z.property
  change (∑ q : QSite C L, (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0)) = 0
  rw [hxe, hzr, physical_overlap_eq_commonData_card]
  rcases xEdge_Zinterior_commonData_card_zero_or_two C L hodd e t ht0 htL hteven f r hr hz with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    decide

/-- Direct actual matrix orthogonality for an X interior and strict Z-edge check. -/
theorem Xinterior_zEdge_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x : XSite C L) (z : ZSite C L) (f : F) (r : Grid L)
    (hr : StrictInterior r) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hxr : x.val = site C L (.face f r)) (hze : z.val = site C L (.zEdge e t)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  have hteven : (t : ℕ) % 2 = 0 := by
    have hz := z.property
    rw [hze, level_site] at hz
    simp only [rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hz
    by_contra hp
    simp [hp] at hz
  have hx : gridLevel r.1 r.2 = 0 := by
    rw [← level_face_site C L hodd f r, ← hxr]
    exact x.property
  change (∑ q : QSite C L, (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0)) = 0
  rw [hxr, hze]
  have hs : (∑ q : QSite C L,
      (if UnitAdj C L (site C L (.face f r)) q.val then (1 : F2) else 0) *
      (if UnitAdj C L (site C L (.zEdge e t)) q.val then (1 : F2) else 0)) =
      ((commonData C L (site C L (.zEdge e t)) (site C L (.face f r))).card : F2) := by
    simpa only [mul_comm] using physical_overlap_eq_commonData_card C L
      (site C L (.zEdge e t)) (site C L (.face f r))
  rw [hs]
  rcases zEdge_Xinterior_commonData_card_zero_or_two C L hodd e t ht0 htL hteven f r hr hx with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    decide

end FiniteEdgeInterior
end FractionalDimension.Subdivision