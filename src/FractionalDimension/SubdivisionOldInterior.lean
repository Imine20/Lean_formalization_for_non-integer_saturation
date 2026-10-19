import FractionalDimension.SubdivisionBoundaryNeighbors

/-!
# Original-check versus face-interior blocks of the physical subdivision

The common physical support is empty or the two first-step points at the
corresponding original corner. Shared-face multiplicity never counts as an edge.
-/

namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

/-- Recognize an original X-edge first step in the canonical face key. -/
theorem faceKey_eq_xFirst_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 1 < L)
    (f : F) (e : XEdge C) (u v : ℕ) :
    faceKey C L f u v = rawKey C L (.xEdge e (firstStep L (by omega))) ↔
    (u = 1 ∧ v = 0 ∧ C.x f = e.val.1 ∧ C.q0 f = e.val.2) ∨
      (u = 0 ∧ v = 1 ∧ C.x f = e.val.1 ∧ C.q1 f = e.val.2) := by
  have hL0 : 0 ≠ L := by omega
  have h1L : 1 ≠ L := by omega
  simp only [rawKey, firstStep, Nat.one_ne_zero, h1L, ↓reduceIte]
  constructor
  · intro h
    unfold faceKey at h
    split_ifs at h with h00 hL0 hLL h0L hv0 huL hvL hu0
    · obtain ⟨hx, hq, ht⟩ := VertexKey.xEdge.inj h
      exact Or.inl ⟨ht, hv0, hx, hq⟩
    · obtain ⟨hx, hq, ht⟩ := VertexKey.xEdge.inj h
      exact Or.inr ⟨hu0, ht, hx, hq⟩
  · rintro (⟨rfl, rfl, hx, hq⟩ | ⟨rfl, rfl, hx, hq⟩) <;>
      simp [faceKey, hL0, h1L, hx, hq]

/-- Recognize an original Z-edge first step, oriented from its Z endpoint. -/
theorem faceKey_eq_zFirst_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 1 < L)
    (f : F) (e : ZEdge C) (u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) :
    faceKey C L f u v = rawKey C L (.zEdge e (firstStep L (by omega))) ↔
    (u = L ∧ v = L - 1 ∧ C.z f = e.val.1 ∧ C.q0 f = e.val.2) ∨
      (u = L - 1 ∧ v = L ∧ C.z f = e.val.1 ∧ C.q1 f = e.val.2) := by
  have hL0 : L ≠ 0 := by omega
  have h1L : 1 ≠ L := by omega
  have hLm0 : L - 1 ≠ 0 := by omega
  have hLmL : L - 1 ≠ L := by omega
  have hsub : L - (L - 1) = 1 := by omega
  simp only [rawKey, firstStep, Nat.one_ne_zero, h1L, ↓reduceIte]
  constructor
  · intro h
    unfold faceKey at h
    split_ifs at h with h00 hL0 hLL h0L hv0 huL hvL hu0
    · obtain ⟨hz, hq, ht⟩ := VertexKey.zEdge.inj h
      exact Or.inl ⟨huL, by omega, hz, hq⟩
    · obtain ⟨hz, hq, ht⟩ := VertexKey.zEdge.inj h
      exact Or.inr ⟨by omega, hvL, hz, hq⟩
  · rintro (⟨rfl, rfl, hz, hq⟩ | ⟨rfl, rfl, hz, hq⟩) <;>
      simp [faceKey, hL0, hLm0, hLmL, hsub, hz, hq]

/-- Only the first interior corner can share data with an original X check. -/
theorem oldX_interior_common_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 1 < L) (f : F) (r : Grid L) (hr : StrictInterior r) (x : X) (w : Site C L) :
    (UnitAdj C L (site C L (.oldX x)) w ∧ UnitAdj C L (site C L (.face f r)) w) ↔
    x = C.x f ∧ r = (firstStep L (by omega),
      firstStep L (by omega)) ∧
      (w = site C L (.face f (firstStep L (by omega), 0)) ∨
       w = site C L (.face f (0, firstStep L (by omega)))) := by
  have hpos : 0 < L := by omega
  constructor
  · rintro ⟨hxw, hrw⟩
    obtain ⟨e, hex, hwe⟩ := (oldX_unitAdj_iff C L hpos x w).mp hxw
    obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr w).mp hrw
    have hk := (site_eq_iff_key_eq C L (.face f q) (.xEdge e (firstStep L hpos))).mp
      (hq.trans hwe)
    change faceKey C L f q.1 q.2 = rawKey C L (.xEdge e (firstStep L hpos)) at hk
    rcases (faceKey_eq_xFirst_iff C L hL f e q.1 q.2).mp hk with
      ⟨hqu, hqv, hfx, _⟩ | ⟨hqu, hqv, hfx, _⟩
    all_goals
      have hcorner : r = (firstStep L hpos, firstStep L hpos) := by
        apply Prod.ext <;> apply Fin.ext
        all_goals
          have hu0 := hr.1
          have hv0 := hr.2.2.1
          simp only [gridAdj, near, Fin.ext_iff] at hrq
          simp only [firstStep]
          omega
      refine ⟨hex.symm.trans hfx.symm, hcorner, ?_⟩
    · left
      have heq : q = (firstStep L hpos, 0) := Prod.ext (Fin.ext hqu) (Fin.ext hqv)
      exact hq.symm.trans (congrArg (fun t : Grid L => site C L (.face f t)) heq)
    · right
      have heq : q = (0, firstStep L hpos) := Prod.ext (Fin.ext hqu) (Fin.ext hqv)
      exact hq.symm.trans (congrArg (fun t : Grid L => site C L (.face f t)) heq)
  · rintro ⟨rfl, rfl, rfl | rfl⟩
    · constructor
      · apply (oldX_unitAdj_iff C L hpos _ _).mpr
        exact ⟨⟨(C.x f, C.q0 f), C.xq0 f⟩, rfl, bottom_gluing C L hpos f _⟩
      · apply (interior_unitAdj_iff C L f _ hr _).mpr
        exact ⟨_, rfl, by simp [gridAdj, near, firstStep]⟩
    · constructor
      · apply (oldX_unitAdj_iff C L hpos _ _).mpr
        exact ⟨⟨(C.x f, C.q1 f), C.xq1 f⟩, rfl, left_gluing C L hpos f _⟩
      · apply (interior_unitAdj_iff C L f _ hr _).mpr
        exact ⟨_, rfl, by simp [gridAdj, near, firstStep]⟩

/-- At subdivision size greater than one original X and Z checks share no qubit. -/
theorem oldX_oldZ_no_common (C : TannerSquares X Q Z F) (L : ℕ) (hL : 1 < L)
    (x : X) (z : Z) (w : Site C L) :
    ¬ (UnitAdj C L (site C L (.oldX x)) w ∧ UnitAdj C L (site C L (.oldZ z)) w) := by
  rintro ⟨hxw, hzw⟩
  obtain ⟨e, _, hxe⟩ := (oldX_unitAdj_iff C L (by omega) x w).mp hxw
  obtain ⟨d, _, hzd⟩ := (oldZ_unitAdj_iff C L (by omega) z w).mp hzw
  have hk := (site_eq_iff_key_eq C L _ _).mp (hxe.symm.trans hzd)
  have h1L : 1 ≠ L := by omega
  simp [rawKey, firstStep, h1L] at hk

/-- Only the last interior corner can share data with an original Z check. -/
theorem oldZ_interior_common_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 1 < L) (f : F) (r : Grid L) (hr : StrictInterior r) (z : Z) (w : Site C L) :
    (UnitAdj C L (site C L (.oldZ z)) w ∧ UnitAdj C L (site C L (.face f r)) w) ↔
    z = C.z f ∧ r = (Fin.rev (firstStep L (by omega)), Fin.rev (firstStep L (by omega))) ∧
      (w = site C L (.face f (Fin.last L, Fin.rev (firstStep L (by omega)))) ∨
       w = site C L (.face f (Fin.rev (firstStep L (by omega)), Fin.last L))) := by
  have hpos : 0 < L := by omega
  constructor
  · rintro ⟨hzw, hrw⟩
    obtain ⟨e, hez, hwe⟩ := (oldZ_unitAdj_iff C L hpos z w).mp hzw
    obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr w).mp hrw
    have hk := (site_eq_iff_key_eq C L (.face f q) (.zEdge e (firstStep L hpos))).mp
      (hq.trans hwe)
    change faceKey C L f q.1 q.2 = rawKey C L (.zEdge e (firstStep L hpos)) at hk
    rcases (faceKey_eq_zFirst_iff C L hL f e q.1 q.2 (by omega) (by omega)).mp hk with
      ⟨hqu, hqv, hfz, _⟩ | ⟨hqu, hqv, hfz, _⟩
    all_goals
      have hcorner : r = (Fin.rev (firstStep L hpos), Fin.rev (firstStep L hpos)) := by
        apply Prod.ext <;> apply Fin.ext
        all_goals
          have huL := hr.2.1
          have hvL := hr.2.2.2
          simp only [gridAdj, near, Fin.ext_iff] at hrq
          simp only [Fin.val_rev, firstStep]
          omega
      refine ⟨hez.symm.trans hfz.symm, hcorner, ?_⟩
    · left
      have heq : q = (Fin.last L, Fin.rev (firstStep L hpos)) :=
        Prod.ext (Fin.ext hqu) (Fin.ext hqv)
      exact hq.symm.trans (congrArg (fun t : Grid L => site C L (.face f t)) heq)
    · right
      have heq : q = (Fin.rev (firstStep L hpos), Fin.last L) :=
        Prod.ext (Fin.ext hqu) (Fin.ext hqv)
      exact hq.symm.trans (congrArg (fun t : Grid L => site C L (.face f t)) heq)
  · rintro ⟨rfl, rfl, rfl | rfl⟩
    · constructor
      · apply (oldZ_unitAdj_iff C L hpos _ _).mpr
        refine ⟨⟨(C.z f, C.q0 f), C.zq0 f⟩, rfl, ?_⟩
        simpa only [Fin.rev_rev] using right_gluing C L hpos f (Fin.rev (firstStep L hpos))
      · apply (interior_unitAdj_iff C L f _ hr _).mpr
        refine ⟨_, rfl, ?_⟩
        have : L - 1 + 1 = L := by omega
        simp [gridAdj, near, firstStep, Fin.val_rev, this]
    · constructor
      · apply (oldZ_unitAdj_iff C L hpos _ _).mpr
        refine ⟨⟨(C.z f, C.q1 f), C.zq1 f⟩, rfl, ?_⟩
        simpa only [Fin.rev_rev] using top_gluing C L hpos f (Fin.rev (firstStep L hpos))
      · apply (interior_unitAdj_iff C L f _ hr _).mpr
        refine ⟨_, rfl, ?_⟩
        have : L - 1 + 1 = L := by omega
        simp [gridAdj, near, firstStep, Fin.val_rev, this]

/-- The two data neighbors beside the original X corner of a named face. -/
def oldXCornerData (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hpos : 0 < L) (f : F) (side : Bool) : QSite C L :=
  ⟨site C L (.face f (if side then (0, firstStep L hpos) else (firstStep L hpos, 0))), by
    rw [level_face_site C L hodd]
    cases side <;> norm_num [gridLevel, firstStep]⟩

/-- The two data neighbors beside the original Z corner, with check orientation. -/
def oldZCornerData (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hpos : 0 < L) (f : F) (side : Bool) : QSite C L :=
  ⟨site C L (.face f (if side then (Fin.rev (firstStep L hpos), Fin.last L)
    else (Fin.last L, Fin.rev (firstStep L hpos)))), by
    rw [level_face_site C L hodd]
    have hm : (L - 1) % 2 = 0 := by omega
    cases side <;> simp [gridLevel, firstStep, Fin.val_rev, hodd, hm]⟩

theorem oldXCornerData_ne (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hpos : 0 < L) (f : F) :
    oldXCornerData C L hodd hpos f false ≠ oldXCornerData C L hodd hpos f true := by
  intro h
  have hs := congrArg (fun w : QSite C L => w.val) h
  change site C L (.face f (firstStep L hpos, 0)) =
    site C L (.face f (0, firstStep L hpos)) at hs
  have hc := congrArg (fun p : Grid L => (p.1 : ℕ)) (face_site_injective C L f hs)
  norm_num [firstStep] at hc

theorem oldZCornerData_ne (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hpos : 0 < L) (f : F) :
    oldZCornerData C L hodd hpos f false ≠ oldZCornerData C L hodd hpos f true := by
  intro h
  have hs := congrArg (fun w : QSite C L => w.val) h
  change site C L (.face f (Fin.last L, Fin.rev (firstStep L hpos))) =
    site C L (.face f (Fin.rev (firstStep L hpos), Fin.last L)) at hs
  have hc := congrArg (fun p : Grid L => (p.1 : ℕ)) (face_site_injective C L f hs)
  simp only [Fin.val_last, Fin.val_rev, firstStep] at hc
  omega

open scoped Classical

section FiniteOverlap
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- A common-data description as one distinct pair has even binary parity. -/
theorem commonData_card_zero_or_two_of_pair (C : TannerSquares X Q Z F) (L : ℕ)
    (x z : Site C L) (a b : QSite C L) (hab : a ≠ b) (P : Prop)
    (h : ∀ w : QSite C L,
      (UnitAdj C L x w.val ∧ UnitAdj C L z w.val) ↔ P ∧ (w = a ∨ w = b)) :
    (commonData C L x z).card = 0 ∨ (commonData C L x z).card = 2 := by
  classical
  by_cases hP : P
  · right
    have heq : commonData C L x z = {a, b} := by
      ext w
      simp only [mem_commonData, h w, hP, true_and, Finset.mem_insert, Finset.mem_singleton]
    simp [heq, hab]
  · left
    have heq : commonData C L x z = ∅ := by
      ext w
      simp only [mem_commonData, h w, hP, false_and, Finset.notMem_empty]
    simp [heq]

/-- The actual old-X versus interior row common support is zero or two qubits. -/
theorem oldX_interior_commonData_card_zero_or_two (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hL : 1 < L) (x : X) (f : F) (r : Grid L)
    (hr : StrictInterior r) :
    (commonData C L (site C L (.oldX x)) (site C L (.face f r))).card = 0 ∨
      (commonData C L (site C L (.oldX x)) (site C L (.face f r))).card = 2 := by
  apply commonData_card_zero_or_two_of_pair C L _ _
    (oldXCornerData C L hodd (by omega) f false) (oldXCornerData C L hodd (by omega) f true)
    (oldXCornerData_ne C L hodd (by omega) f)
    (x = C.x f ∧ r = (firstStep L (by omega), firstStep L (by omega)))
  intro w
  simpa [oldXCornerData, Subtype.ext_iff, and_assoc] using oldX_interior_common_iff C L hL f r hr x w.val

/-- The actual old-Z versus interior row common support is zero or two qubits. -/
theorem oldZ_interior_commonData_card_zero_or_two (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hL : 1 < L) (z : Z) (f : F) (r : Grid L)
    (hr : StrictInterior r) :
    (commonData C L (site C L (.oldZ z)) (site C L (.face f r))).card = 0 ∨
      (commonData C L (site C L (.oldZ z)) (site C L (.face f r))).card = 2 := by
  apply commonData_card_zero_or_two_of_pair C L _ _
    (oldZCornerData C L hodd (by omega) f false) (oldZCornerData C L hodd (by omega) f true)
    (oldZCornerData_ne C L hodd (by omega) f)
    (z = C.z f ∧ r = (Fin.rev (firstStep L (by omega)), Fin.rev (firstStep L (by omega))))
  intro w
  simpa [oldZCornerData, Subtype.ext_iff, and_assoc] using oldZ_interior_common_iff C L hL f r hr z w.val

/-- Direct physical matrix statement for original X checks and strict Z interiors. -/
theorem oldX_interior_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x : XSite C L) (z : ZSite C L)
    (ox : X) (f : F) (r : Grid L) (hr : StrictInterior r)
    (hx : x.val = site C L (.oldX ox)) (hz : z.val = site C L (.face f r)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  change (∑ q : QSite C L, (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0)) = 0
  rw [hx, hz, physical_overlap_eq_commonData_card]
  have hL : 1 < L := by have := hr.1; have := hr.2.1; omega
  rcases oldX_interior_commonData_card_zero_or_two C L hodd hL ox f r hr with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    decide

/-- Direct physical matrix statement for strict X interiors and original Z checks. -/
theorem interior_oldZ_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (x : XSite C L) (z : ZSite C L)
    (f : F) (r : Grid L) (hr : StrictInterior r) (oz : Z)
    (hx : x.val = site C L (.face f r)) (hz : z.val = site C L (.oldZ oz)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  change (∑ q : QSite C L, (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0)) = 0
  rw [hx, hz]
  have hs : (∑ q : QSite C L,
      (if UnitAdj C L (site C L (.face f r)) q.val then (1 : F2) else 0) *
      (if UnitAdj C L (site C L (.oldZ oz)) q.val then (1 : F2) else 0)) =
      ((commonData C L (site C L (.oldZ oz)) (site C L (.face f r))).card : F2) := by
    simpa only [mul_comm] using physical_overlap_eq_commonData_card C L
      (site C L (.oldZ oz)) (site C L (.face f r))
  rw [hs]
  have hL : 1 < L := by have := hr.1; have := hr.2.1; omega
  rcases oldZ_interior_commonData_card_zero_or_two C L hodd hL oz f r hr with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    decide

/-- For nontrivial subdivisions the original X/Z physical row block is disjoint. -/
theorem oldX_oldZ_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hL : 1 < L) (x : XSite C L) (z : ZSite C L) (ox : X) (oz : Z)
    (hx : x.val = site C L (.oldX ox)) (hz : z.val = site C L (.oldZ oz)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  change (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0) = 0
  rw [hx, hz]
  have hn := oldX_oldZ_no_common C L hL ox oz q.val
  by_cases hq : UnitAdj C L (site C L (.oldX ox)) q.val
  · have hzq : ¬ UnitAdj C L (site C L (.oldZ oz)) q.val := fun hzq => hn ⟨hq, hzq⟩
    simp [hq, hzq]
  · simp [hq]

end FiniteOverlap

end FractionalDimension.Subdivision