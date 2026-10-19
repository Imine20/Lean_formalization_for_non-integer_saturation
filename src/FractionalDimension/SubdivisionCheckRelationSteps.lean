import FractionalDimension.SubdivisionChainMap
import FractionalDimension.SubdivisionStabilizerInterior

namespace FractionalDimension.Subdivision
open scoped Classical
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- An X-edge data column has exactly its two same-chain X-check contributions. -/
theorem Xedge_column_sum_pair (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (c : XSite C L → F2) (v : QSite C L) (e : XEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (htodd : (t : ℕ) % 2 = 1) (hv : v.val = site C L (.xEdge e t)) :
    (∑ x : XSite C L, HXsub C L x v * c x) =
      c (xChainCheck C L e (prevDataIndex t ht0)
        (by simp only [prevDataIndex]; omega) (by simp only [prevDataIndex]; omega)) +
      c (xChainCheck C L e (nextDataIndex t htL)
        (by simp only [nextDataIndex]; omega) (by simp only [nextDataIndex]; omega)) := by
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
  let fval : XSite C L → F2 := fun x => HXsub C L x v * c x
  have ha : fval a = c a := by
    have hadj : UnitAdj C L a.val v.val := by
      rw [hv]
      refine ⟨.xEdge e (prevDataIndex t ht0), .xEdge e t, rfl, rfl, rfl, ?_⟩
      left
      simp only [prevDataIndex]
      omega
    have hH := (HXsub_eq_one_iff C L a v).mpr hadj
    change HXsub C L a v * c a = _
    rw [hH]
    simp only [one_mul]
  have hb : fval b = c b := by
    have hadj : UnitAdj C L b.val v.val := by
      rw [hv]
      refine ⟨.xEdge e (nextDataIndex t htL), .xEdge e t, rfl, rfl, rfl, ?_⟩
      right
      rfl
    have hH := (HXsub_eq_one_iff C L b v).mpr hadj
    change HXsub C L b v * c b = _
    rw [hH]
    simp only [one_mul]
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
    _ = c a + c b := by rw [ha, hb]

/-- A Z-edge data column has exactly its two same-chain Z-check contributions. -/
theorem Zedge_column_sum_pair (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (c : ZSite C L → F2) (v : QSite C L) (e : ZEdge C)
    (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (htodd : (t : ℕ) % 2 = 1) (hv : v.val = site C L (.zEdge e t)) :
    (∑ x : ZSite C L, HZsub C L x v * c x) =
      c (zChainCheck C L e (prevDataIndex t ht0)
        (by simp only [prevDataIndex]; omega) (by simp only [prevDataIndex]; omega)) +
      c (zChainCheck C L e (nextDataIndex t htL)
        (by simp only [nextDataIndex]; omega) (by simp only [nextDataIndex]; omega)) := by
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
  let fval : ZSite C L → F2 := fun x => HZsub C L x v * c x
  have ha : fval a = c a := by
    have hadj : UnitAdj C L a.val v.val := by
      rw [hv]
      refine ⟨.zEdge e (prevDataIndex t ht0), .zEdge e t, rfl, rfl, rfl, ?_⟩
      left
      simp only [prevDataIndex]
      omega
    have hH := (HZsub_eq_one_iff C L a v).mpr hadj
    change HZsub C L a v * c a = _
    rw [hH]
    simp only [one_mul]
  have hb : fval b = c b := by
    have hadj : UnitAdj C L b.val v.val := by
      rw [hv]
      refine ⟨.zEdge e (nextDataIndex t htL), .zEdge e t, rfl, rfl, rfl, ?_⟩
      right
      rfl
    have hH := (HZsub_eq_one_iff C L b v).mpr hadj
    change HZsub C L b v * c b = _
    rw [hH]
    simp only [one_mul]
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
    _ = c a + c b := by rw [ha, hb]


/-- Over the binary field, two coefficients summing to zero are equal. -/
theorem binary_eq_of_add_eq_zero (a b : F2) (h : a + b = 0) : a = b := by
  have he := congrArg (fun t : F2 => t + b) h
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using he

/-- A vanishing binary column with exactly two distinct physical neighbors
forces their arbitrary coefficients to agree. -/
theorem check_coeff_eq_of_card_two (C : TannerSquares X Q Z F) (L : ℕ)
    (v : QSite C L) (color : ℕ) (a : {s : Site C L // level C L s = color} → F2)
    (hsum : (∑ s : {s : Site C L // level C L s = color},
      if UnitAdj C L s.val v.val then a s else 0) = 0)
    (hcard : (checkNeighborsAtLevel C L v color).card = 2)
    (x y : {s : Site C L // level C L s = color}) (hxy : x ≠ y)
    (hx : UnitAdj C L x.val v.val) (hy : UnitAdj C L y.val v.val) : a x = a y := by
  classical
  have hsub : ({x, y} : Finset _) ⊆ checkNeighborsAtLevel C L v color := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp [checkNeighborsAtLevel, hx]
    · simp [checkNeighborsAtLevel, hy]
  have heq : checkNeighborsAtLevel C L v color = {x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    simp [hcard, hxy]
  have hzero : (∑ s ∈ checkNeighborsAtLevel C L v color, a s) = 0 := by
    simpa only [checkNeighborsAtLevel, Finset.sum_filter] using hsum
  rw [heq] at hzero
  have hz : a x + a y = 0 := by simpa [hxy] using hzero
  exact binary_eq_of_add_eq_zero _ _ hz

/-- An actual X-check relation has equal coefficients on both neighbors of any
strict face-interior data point. -/
theorem interior_Xcheck_coeff_eq (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : XSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ x : XSite C L, HXsub C L x v * a x) = 0)
    (v : QSite C L) (f : F) (p : Grid L) (hp : StrictInterior p)
    (hv : v.val = site C L (.face f p)) (x y : XSite C L) (hxy : x ≠ y)
    (hx : UnitAdj C L x.val v.val) (hy : UnitAdj C L y.val v.val) : a x = a y := by
  have hdata : gridLevel p.1 p.2 = 1 := by
    rw [← level_face_site C L hodd f p, ← hv]
    exact v.property
  apply check_coeff_eq_of_card_two C L v 0 a ?_ ?_ x y hxy hx hy
  · simpa only [HXsub, ite_mul, one_mul, zero_mul] using hrel v
  · rw [checkNeighborsAtLevel_card_eq_grid C L hodd v f p hp hv]
    exact gridNeighborsAtLevel_card_two p hp hdata 0 (Or.inl rfl)

/-- The dual coefficient propagation follows from the two actual Z neighbors. -/
theorem interior_Zcheck_coeff_eq (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : ZSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ z : ZSite C L, HZsub C L z v * a z) = 0)
    (v : QSite C L) (f : F) (p : Grid L) (hp : StrictInterior p)
    (hv : v.val = site C L (.face f p)) (x y : ZSite C L) (hxy : x ≠ y)
    (hx : UnitAdj C L x.val v.val) (hy : UnitAdj C L y.val v.val) : a x = a y := by
  have hdata : gridLevel p.1 p.2 = 1 := by
    rw [← level_face_site C L hodd f p, ← hv]
    exact v.property
  apply check_coeff_eq_of_card_two C L v 2 a ?_ ?_ x y hxy hx hy
  · simpa only [HZsub, ite_mul, one_mul, zero_mul] using hrel v
  · rw [checkNeighborsAtLevel_card_eq_grid C L hodd v f p hp hv]
    exact gridNeighborsAtLevel_card_two p hp hdata 2 (Or.inr rfl)
end FractionalDimension.Subdivision
