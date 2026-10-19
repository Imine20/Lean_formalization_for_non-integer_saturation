import FractionalDimension.SubdivisionStabilizerEdges

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

noncomputable def chosenPath (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (x : X) (q : Q) (z : Z) (hx : C.HX x q = 1) (hz : C.HZ z q = 1) : F × Fin 2 :=
  Classical.choose (hpaths x q z hx hz)

theorem chosenPath_match (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (x : X) (q : Q) (z : Z) (hx : C.HX x q = 1) (hz : C.HZ z q = 1) :
    PathMatch C x q z (chosenPath C hpaths x q z hx hz) :=
  (Classical.choose_spec (hpaths x q z hx hz)).1

theorem chosenPath_unique (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (x : X) (q : Q) (z : Z) (hx : C.HX x q = 1) (hz : C.HZ z q = 1)
    (p : F × Fin 2) (hp : PathMatch C x q z p) :
    p = chosenPath C hpaths x q z hx hz :=
  (Classical.choose_spec (hpaths x q z hx hz)).2 p hp

theorem qCorner_X_incidence (C : TannerSquares X Q Z F) (f : F) (i : Fin 2) :
    C.HX (C.x f) (qCorner C f i) = 1 := by
  fin_cases i
  · exact C.xq0 f
  · exact C.xq1 f

theorem qCorner_Z_incidence (C : TannerSquares X Q Z F) (f : F) (i : Fin 2) :
    C.HZ (C.z f) (qCorner C f i) = 1 := by
  fin_cases i
  · exact C.zq0 f
  · exact C.zq1 f

/-- Inward neighbors of odd Z-edge data are X checks. -/
theorem ZInward_data_Xlevel (L : ℕ) (hodd : L % 2 = 1) (hL : 0 < L)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) (i : Fin 2) :
    gridLevel (ZInward L hL t i).1 (ZInward L hL t i).2 = 0 := by
  have heven : (lastStep L hL : ℕ) % 2 = 0 := by
    simp only [lastStep, Fin.val_rev]
    change (L + 1 - 1 - 1) % 2 = 0
    omega
  have hrev : (Fin.rev t : ℕ) % 2 = 0 := by
    simp only [Fin.val_rev]
    have := t.isLt
    omega
  fin_cases i
  · change gridLevel (lastStep L hL) (Fin.rev t) = 0
    simp only [gridLevel, heven, hrev, ↓reduceIte]
  · change gridLevel (Fin.rev t) (lastStep L hL) = 0
    simp only [gridLevel, heven, hrev, ↓reduceIte]

/-- Inward neighbors of odd X-edge data are Z checks. -/
theorem XInward_data_Zlevel (L : ℕ) (hL : 0 < L)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) (i : Fin 2) :
    gridLevel (XInward L hL t i).1 (XInward L hL t i).2 = 2 := by
  fin_cases i <;> simp [XInward, gridLevel, htodd, firstStep]

noncomputable def xPathCheck (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (hL : 0 < L) (d : ZEdge C)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1)
    (x : X) (hx : C.HX x d.val.2 = 1) : XSite C L :=
  let p := chosenPath C hpaths x d.val.2 d.val.1 hx d.property
  ⟨site C L (.face p.1 (ZInward L hL t p.2)),
    (level_face_site C L hodd p.1 _).trans (ZInward_data_Xlevel L hodd hL t htodd p.2)⟩

noncomputable def zPathCheck (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (hL : 0 < L) (d : XEdge C)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1)
    (z : Z) (hz : C.HZ z d.val.2 = 1) : ZSite C L :=
  let p := chosenPath C hpaths d.val.1 d.val.2 z d.property hz
  ⟨site C L (.face p.1 (XInward L hL t p.2)),
    (level_face_site C L hodd p.1 _).trans (XInward_data_Zlevel L hL t htodd p.2)⟩
section FinitePairedEdges
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The opposite-incidence-edge block of F1 δ = δ F2 follows by a genuine
bijection from original X-Q incidences to distinct paired physical X checks. -/
theorem liftChecksX_Zedge_row (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (c : X → F2) (v : QSite C L) (d : ZEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (htodd : (t : ℕ) % 2 = 1) (hv : v.val = site C L (.zEdge d t)) :
    (∑ x : XSite C L, HXsub C L x v * liftChecksX C L c x) =
      ∑ x : X, C.HX x d.val.2 * c x := by
  classical
  have hL : 0 < L := by omega
  have hLgt1 : 1 < L := by omega
  have hsub : (∑ x : XSite C L, HXsub C L x v * liftChecksX C L c x) =
      ∑ x ∈ Finset.univ.filter (fun x : XSite C L => UnitAdj C L x.val v.val), liftChecksX C L c x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : UnitAdj C L x.val v.val <;> simp [HXsub, hx]
  rw [hsub, binary_row_sum_filter]
  symm
  refine Finset.sum_bij (fun x hx => xPathCheck C hpaths L hodd hL d t htodd x
    (Finset.mem_filter.mp hx).2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply unitAdj_symm C L
    rw [hv]
    apply (zEdge_unitAdj_corner_iff C L hL d t ht0 htL _).mpr
    let p := chosenPath C hpaths x d.val.2 d.val.1 (Finset.mem_filter.mp hx).2 d.property
    have hp := chosenPath_match C hpaths x d.val.2 d.val.1 (Finset.mem_filter.mp hx).2 d.property
    exact Or.inr ⟨p.1, p.2, hp.2.1, hp.2.2, rfl⟩
  · intro x hx y hy hxy
    let p := chosenPath C hpaths x d.val.2 d.val.1 (Finset.mem_filter.mp hx).2 d.property
    let r := chosenPath C hpaths y d.val.2 d.val.1 (Finset.mem_filter.mp hy).2 d.property
    have heq : site C L (.face p.1 (ZInward L hL t p.2)) =
        site C L (.face r.1 (ZInward L hL t r.2)) := congrArg Subtype.val hxy
    have hpr := ((interior_site_eq_face_iff C L p.1 r.1 _ _
      (ZInward_strict L hLgt1 t ht0 htL p.2)).mp heq).1
    have hp := chosenPath_match C hpaths x d.val.2 d.val.1 (Finset.mem_filter.mp hx).2 d.property
    have hr := chosenPath_match C hpaths y d.val.2 d.val.1 (Finset.mem_filter.mp hy).2 d.property
    exact hp.1.symm.trans ((congrArg C.x hpr).trans hr.1)
  · intro x hx
    have hvx := unitAdj_symm C L (Finset.mem_filter.mp hx).2
    rw [hv] at hvx
    rcases (zEdge_unitAdj_corner_iff C L hL d t ht0 htL x.val).mp hvx with
      ⟨s, hts, hxs⟩ | ⟨f, i, hfz, hfq, hxf⟩
    · have hseven : (s : ℕ) % 2 = 0 := by unfold near at hts; omega
      have hsL : (s : ℕ) < L := by have := s.isLt; omega
      have hzlevel := (zChainCheck C L d s hseven hsL).property
      have hxlevel := x.property
      rw [hxs] at hxlevel
      change level C L (site C L (.zEdge d s)) = 2 at hzlevel
      omega
    · have hinc : C.HX (C.x f) d.val.2 = 1 := by
        rw [← hfq]
        exact qCorner_X_incidence C f i
      have hm : C.x f ∈ Finset.univ.filter (fun x => C.HX x d.val.2 = 1) := by simp [hinc]
      refine ⟨C.x f, hm, ?_⟩
      have hp : PathMatch C (C.x f) d.val.2 d.val.1 (f, i) := ⟨rfl, hfz, hfq⟩
      have hchosen := chosenPath_unique C hpaths (C.x f) d.val.2 d.val.1 hinc d.property (f, i) hp
      apply Subtype.ext
      change site C L (.face (chosenPath C hpaths (C.x f) d.val.2 d.val.1 _ _).1
        (ZInward L hL t (chosenPath C hpaths (C.x f) d.val.2 d.val.1 _ _).2)) = x.val
      rw [← hchosen]
      exact hxf.symm
  · intro x hx
    let p := chosenPath C hpaths x d.val.2 d.val.1 (Finset.mem_filter.mp hx).2 d.property
    have hp := chosenPath_match C hpaths x d.val.2 d.val.1 (Finset.mem_filter.mp hx).2 d.property
    have hface := liftChecksX_face C L hodd c (xPathCheck C hpaths L hodd hL d t htodd x
      (Finset.mem_filter.mp hx).2) p.1 (ZInward L hL t p.2) rfl
    exact (hface.trans (congrArg c hp.1)).symm

/-- Dual opposite-edge row identity, using the same original paired paths. -/
theorem liftChecksZ_Xedge_row (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (c : Z → F2) (v : QSite C L) (d : XEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (htodd : (t : ℕ) % 2 = 1) (hv : v.val = site C L (.xEdge d t)) :
    (∑ z : ZSite C L, HZsub C L z v * liftChecksZ C L c z) =
      ∑ z : Z, C.HZ z d.val.2 * c z := by
  classical
  have hL : 0 < L := by omega
  have hLgt1 : 1 < L := by omega
  have hsub : (∑ z : ZSite C L, HZsub C L z v * liftChecksZ C L c z) =
      ∑ z ∈ Finset.univ.filter (fun z : ZSite C L => UnitAdj C L z.val v.val), liftChecksZ C L c z := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : UnitAdj C L z.val v.val <;> simp [HZsub, hz]
  rw [hsub, binary_row_sum_filter]
  symm
  refine Finset.sum_bij (fun z hz => zPathCheck C hpaths L hodd hL d t htodd z
    (Finset.mem_filter.mp hz).2) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply unitAdj_symm C L
    rw [hv]
    apply (xEdge_unitAdj_corner_iff C L hL d t ht0 htL _).mpr
    let p := chosenPath C hpaths d.val.1 d.val.2 z d.property (Finset.mem_filter.mp hz).2
    have hp := chosenPath_match C hpaths d.val.1 d.val.2 z d.property (Finset.mem_filter.mp hz).2
    exact Or.inr ⟨p.1, p.2, hp.1, hp.2.2, rfl⟩
  · intro z hz y hy hzy
    let p := chosenPath C hpaths d.val.1 d.val.2 z d.property (Finset.mem_filter.mp hz).2
    let r := chosenPath C hpaths d.val.1 d.val.2 y d.property (Finset.mem_filter.mp hy).2
    have heq : site C L (.face p.1 (XInward L hL t p.2)) =
        site C L (.face r.1 (XInward L hL t r.2)) := congrArg Subtype.val hzy
    have hpr := ((interior_site_eq_face_iff C L p.1 r.1 _ _
      (XInward_strict L hLgt1 t ht0 htL p.2)).mp heq).1
    have hp := chosenPath_match C hpaths d.val.1 d.val.2 z d.property (Finset.mem_filter.mp hz).2
    have hr := chosenPath_match C hpaths d.val.1 d.val.2 y d.property (Finset.mem_filter.mp hy).2
    exact hp.2.1.symm.trans ((congrArg C.z hpr).trans hr.2.1)
  · intro z hz
    have hvz := unitAdj_symm C L (Finset.mem_filter.mp hz).2
    rw [hv] at hvz
    rcases (xEdge_unitAdj_corner_iff C L hL d t ht0 htL z.val).mp hvz with
      ⟨s, hts, hzs⟩ | ⟨f, i, hfx, hfq, hzf⟩
    · have hseven : (s : ℕ) % 2 = 0 := by unfold near at hts; omega
      have hsL : (s : ℕ) < L := by have := s.isLt; omega
      have hxlevel := (xChainCheck C L d s hseven hsL).property
      have hzlevel := z.property
      rw [hzs] at hzlevel
      change level C L (site C L (.xEdge d s)) = 0 at hxlevel
      omega
    · have hinc : C.HZ (C.z f) d.val.2 = 1 := by
        rw [← hfq]
        exact qCorner_Z_incidence C f i
      have hm : C.z f ∈ Finset.univ.filter (fun z => C.HZ z d.val.2 = 1) := by simp [hinc]
      refine ⟨C.z f, hm, ?_⟩
      have hp : PathMatch C d.val.1 d.val.2 (C.z f) (f, i) := ⟨hfx, rfl, hfq⟩
      have hchosen := chosenPath_unique C hpaths d.val.1 d.val.2 (C.z f) d.property hinc (f, i) hp
      apply Subtype.ext
      change site C L (.face (chosenPath C hpaths d.val.1 d.val.2 (C.z f) _ _).1
        (XInward L hL t (chosenPath C hpaths d.val.1 d.val.2 (C.z f) _ _).2)) = z.val
      rw [← hchosen]
      exact hzf.symm
  · intro z hz
    let p := chosenPath C hpaths d.val.1 d.val.2 z d.property (Finset.mem_filter.mp hz).2
    have hp := chosenPath_match C hpaths d.val.1 d.val.2 z d.property (Finset.mem_filter.mp hz).2
    have hface := liftChecksZ_face C L hodd c (zPathCheck C hpaths L hodd hL d t htodd z
      (Finset.mem_filter.mp hz).2) p.1 (XInward L hL t p.2) rfl
    exact (hface.trans (congrArg c hp.2.1)).symm
end FinitePairedEdges
end FractionalDimension.Subdivision