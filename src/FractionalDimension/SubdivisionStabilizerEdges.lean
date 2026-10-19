import FractionalDimension.SubdivisionStabilizerRows
import FractionalDimension.SubdivisionLiftCycles

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

theorem xChainCheck_param_eq (C : TannerSquares X Q Z F) (L : ℕ) (e : XEdge C)
    (t s : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (hseven : (s : ℕ) % 2 = 0)
    (htL : (t : ℕ) < L) (hsL : (s : ℕ) < L)
    (h : xChainCheck C L e t hteven htL = xChainCheck C L e s hseven hsL) : t = s := by
  have hk := congrArg (fun x : XSite C L => siteKey C L x.val) h
  simp only [xChainCheck, siteKey_site, rawKey, ne_of_lt htL, ne_of_lt hsL, ↓reduceIte] at hk
  split_ifs at hk with ht0 hs0
  · exact Fin.ext (ht0.trans hs0.symm)
  · exact Fin.ext (VertexKey.xEdge.inj hk).2.2

theorem zChainCheck_param_eq (C : TannerSquares X Q Z F) (L : ℕ) (e : ZEdge C)
    (t s : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (hseven : (s : ℕ) % 2 = 0)
    (htL : (t : ℕ) < L) (hsL : (s : ℕ) < L)
    (h : zChainCheck C L e t hteven htL = zChainCheck C L e s hseven hsL) : t = s := by
  have hk := congrArg (fun z : ZSite C L => siteKey C L z.val) h
  simp only [zChainCheck, siteKey_site, rawKey, ne_of_lt htL, ne_of_lt hsL, ↓reduceIte] at hk
  split_ifs at hk with ht0 hs0
  · exact Fin.ext (ht0.trans hs0.symm)
  · exact Fin.ext (VertexKey.zEdge.inj hk).2.2

section FiniteEdges
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- On X-edge data, the outer X coefficient map has exactly two equal same-chain
contributions; every inward named-face neighbor has the opposite check color. -/
theorem liftChecksX_Xedge_row_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (c : X → F2) (v : QSite C L) (e : XEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (htodd : (t : ℕ) % 2 = 1) (hv : v.val = site C L (.xEdge e t)) :
    (∑ x : XSite C L, HXsub C L x v * liftChecksX C L c x) = 0 := by
  classical
  have hpos : 0 < L := by omega
  have hpeven : (prevDataIndex t ht0 : ℕ) % 2 = 0 := by simp only [prevDataIndex]; omega
  have hneven : (nextDataIndex t htL : ℕ) % 2 = 0 := by simp only [nextDataIndex]; omega
  have hpl : (prevDataIndex t ht0 : ℕ) < L := by simp only [prevDataIndex]; omega
  have hnl : (nextDataIndex t htL : ℕ) < L := by simp only [nextDataIndex]; omega
  let a := xChainCheck C L e (prevDataIndex t ht0) hpeven hpl
  let b := xChainCheck C L e (nextDataIndex t htL) hneven hnl
  have hab : a ≠ b := by
    intro h
    have heq := xChainCheck_param_eq C L e _ _ hpeven hneven hpl hnl h
    have := congrArg Fin.val heq
    simp only [prevDataIndex, nextDataIndex] at this
    omega
  let fval : XSite C L → F2 := fun x => HXsub C L x v * liftChecksX C L c x
  have ha : fval a = c e.val.1 := by
    have hadj : UnitAdj C L a.val v.val := by
      rw [hv]
      refine ⟨.xEdge e (prevDataIndex t ht0), .xEdge e t, rfl, rfl, rfl, ?_⟩
      left
      simp only [prevDataIndex]
      omega
    have hH := (HXsub_eq_one_iff C L a v).mpr hadj
    change HXsub C L a v * liftChecksX C L c a = _
    rw [hH]
    simp only [a, liftChecksX_xChainCheck, one_mul]
  have hb : fval b = c e.val.1 := by
    have hadj : UnitAdj C L b.val v.val := by
      rw [hv]
      refine ⟨.xEdge e (nextDataIndex t htL), .xEdge e t, rfl, rfl, rfl, ?_⟩
      right
      rfl
    have hH := (HXsub_eq_one_iff C L b v).mpr hadj
    change HXsub C L b v * liftChecksX C L c b = _
    rw [hH]
    simp only [b, liftChecksX_xChainCheck, one_mul]
  have hzero (x : XSite C L) (hxa : x ≠ a) (hxb : x ≠ b) : fval x = 0 := by
    by_cases hq : UnitAdj C L x.val v.val
    · have hqx := unitAdj_symm C L hq
      rw [hv] at hqx
      rcases (xEdge_unitAdj_iff C L hpos e t ht0 htL x.val).mp hqx with
        ⟨s, hts, hxs⟩ | ⟨f, _, _, hxf⟩ | ⟨f, _, _, hxf⟩
      · have hs : s = prevDataIndex t ht0 ∨ s = nextDataIndex t htL := by
          rcases hts with hts | hts
          · right
            apply Fin.ext
            simp only [nextDataIndex]
            omega
          · left
            apply Fin.ext
            simp only [prevDataIndex]
            omega
        rcases hs with rfl | rfl
        · exact (hxa (Subtype.ext hxs)).elim
        · exact (hxb (Subtype.ext hxs)).elim
      · have hxlevel := x.property
        rw [hxf, level_face_site C L hodd] at hxlevel
        have hxmod := (gridLevel_zero_iff _ _).mp hxlevel
        change (t : ℕ) % 2 = 0 ∧ _ at hxmod
        omega
      · have hxlevel := x.property
        rw [hxf, level_face_site C L hodd] at hxlevel
        have hxmod := (gridLevel_zero_iff _ _).mp hxlevel
        change _ ∧ (t : ℕ) % 2 = 0 at hxmod
        omega
    · simp [fval, HXsub, hq]
  calc
    _ = fval a + fval b := sum_eq_add_of_zero_outside_pair fval a b hab hzero
    _ = c e.val.1 + c e.val.1 := by rw [ha, hb]
    _ = 0 := CharTwo.add_self_eq_zero _

/-- On Z-edge data, the outer Z coefficient map has exactly two equal same-chain
contributions; every inward named-face neighbor has the opposite check color. -/
theorem liftChecksZ_Zedge_row_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (c : Z → F2) (v : QSite C L) (e : ZEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (htodd : (t : ℕ) % 2 = 1) (hv : v.val = site C L (.zEdge e t)) :
    (∑ x : ZSite C L, HZsub C L x v * liftChecksZ C L c x) = 0 := by
  classical
  have hpos : 0 < L := by omega
  have hpeven : (prevDataIndex t ht0 : ℕ) % 2 = 0 := by simp only [prevDataIndex]; omega
  have hneven : (nextDataIndex t htL : ℕ) % 2 = 0 := by simp only [nextDataIndex]; omega
  have hpl : (prevDataIndex t ht0 : ℕ) < L := by simp only [prevDataIndex]; omega
  have hnl : (nextDataIndex t htL : ℕ) < L := by simp only [nextDataIndex]; omega
  let a := zChainCheck C L e (prevDataIndex t ht0) hpeven hpl
  let b := zChainCheck C L e (nextDataIndex t htL) hneven hnl
  have hab : a ≠ b := by
    intro h
    have heq := zChainCheck_param_eq C L e _ _ hpeven hneven hpl hnl h
    have := congrArg Fin.val heq
    simp only [prevDataIndex, nextDataIndex] at this
    omega
  let fval : ZSite C L → F2 := fun x => HZsub C L x v * liftChecksZ C L c x
  have ha : fval a = c e.val.1 := by
    have hadj : UnitAdj C L a.val v.val := by
      rw [hv]
      refine ⟨.zEdge e (prevDataIndex t ht0), .zEdge e t, rfl, rfl, rfl, ?_⟩
      left
      simp only [prevDataIndex]
      omega
    have hH := (HZsub_eq_one_iff C L a v).mpr hadj
    change HZsub C L a v * liftChecksZ C L c a = _
    rw [hH]
    simp only [a, liftChecksZ_zChainCheck, one_mul]
  have hb : fval b = c e.val.1 := by
    have hadj : UnitAdj C L b.val v.val := by
      rw [hv]
      refine ⟨.zEdge e (nextDataIndex t htL), .zEdge e t, rfl, rfl, rfl, ?_⟩
      right
      rfl
    have hH := (HZsub_eq_one_iff C L b v).mpr hadj
    change HZsub C L b v * liftChecksZ C L c b = _
    rw [hH]
    simp only [b, liftChecksZ_zChainCheck, one_mul]
  have hzero (x : ZSite C L) (hxa : x ≠ a) (hxb : x ≠ b) : fval x = 0 := by
    by_cases hq : UnitAdj C L x.val v.val
    · have hqx := unitAdj_symm C L hq
      rw [hv] at hqx
      rcases (zEdge_unitAdj_iff C L hpos e t ht0 htL x.val).mp hqx with
        ⟨s, hts, hxs⟩ | ⟨f, _, _, hxf⟩ | ⟨f, _, _, hxf⟩
      · have hs : s = prevDataIndex t ht0 ∨ s = nextDataIndex t htL := by
          rcases hts with hts | hts
          · right
            apply Fin.ext
            simp only [nextDataIndex]
            omega
          · left
            apply Fin.ext
            simp only [prevDataIndex]
            omega
        rcases hs with rfl | rfl
        · exact (hxa (Subtype.ext hxs)).elim
        · exact (hxb (Subtype.ext hxs)).elim
      · have hxlevel := x.property
        rw [hxf, level_face_site C L hodd] at hxlevel
        obtain ⟨hu, hw⟩ := (gridLevel_two_iff _ _).mp hxlevel
        simp only [Fin.val_rev, firstStep] at hu hw
        omega
      · have hxlevel := x.property
        rw [hxf, level_face_site C L hodd] at hxlevel
        obtain ⟨hu, hw⟩ := (gridLevel_two_iff _ _).mp hxlevel
        simp only [Fin.val_rev, firstStep] at hu hw
        omega
    · simp [fval, HZsub, hq]
  calc
    _ = fval a + fval b := sum_eq_add_of_zero_outside_pair fval a b hab hzero
    _ = c e.val.1 + c e.val.1 := by rw [ha, hb]
    _ = 0 := CharTwo.add_self_eq_zero _

end FiniteEdges
end FractionalDimension.Subdivision