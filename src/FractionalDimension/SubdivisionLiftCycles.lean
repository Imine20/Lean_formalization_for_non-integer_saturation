import FractionalDimension.SubdivisionLift
import FractionalDimension.SubdivisionUnit

/-!
# Cycle preservation for the actual subdivision middle maps
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

/-- Odd chain parameters are physical data even at the old-qubit endpoint. -/
def zChainData (C : TannerSquares X Q Z F) (L : ℕ) (e : ZEdge C)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) : QSite C L :=
  ⟨site C L (.zEdge e t), by
    change keyLevel (rawKey C L (.zEdge e t)) = 1
    simp only [rawKey]
    split_ifs with ht0 htL
    · omega
    · rfl
    · simp [keyLevel, show (t : ℕ) % 2 ≠ 0 by omega]⟩

def xChainData (C : TannerSquares X Q Z F) (L : ℕ) (e : XEdge C)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) : QSite C L :=
  ⟨site C L (.xEdge e t), by
    change keyLevel (rawKey C L (.xEdge e t)) = 1
    simp only [rawKey]
    split_ifs with ht0 htL
    · omega
    · rfl
    · simp [keyLevel, show (t : ℕ) % 2 ≠ 0 by omega]⟩

@[simp] theorem liftX_zChainData (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2)
    (e : ZEdge C) (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) :
    liftX C L w (zChainData C L e t htodd) = w e.val.2 := by
  change liftXValue C L w _ = _
  simp only [liftXValue, zChainData, siteKey_site, rawKey]
  split_ifs with ht0 htL
  · omega
  · rfl
  · rfl

@[simp] theorem liftZ_xChainData (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2)
    (e : XEdge C) (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) :
    liftZ C L w (xChainData C L e t htodd) = w e.val.2 := by
  change liftZValue C L w _ = _
  simp only [liftZValue, xChainData, siteKey_site, rawKey]
  split_ifs with ht0 htL
  · omega
  · rfl
  · rfl

/-- Even if an odd chain parameter is the old endpoint, its seed-qubit ID is unique. -/
theorem zChainData_qubit_eq (C : TannerSquares X Q Z F) (L : ℕ) (e d : ZEdge C)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1)
    (h : zChainData C L e t htodd = zChainData C L d t htodd) : e.val.2 = d.val.2 := by
  have hk := congrArg (fun v : QSite C L => siteKey C L v.val) h
  change rawKey C L (.zEdge e t) = rawKey C L (.zEdge d t) at hk
  simp only [rawKey] at hk
  split_ifs at hk with ht0 htL
  · omega
  · exact VertexKey.oldQ.inj hk
  · exact (VertexKey.zEdge.inj hk).2.1

theorem xChainData_qubit_eq (C : TannerSquares X Q Z F) (L : ℕ) (e d : XEdge C)
    (t : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1)
    (h : xChainData C L e t htodd = xChainData C L d t htodd) : e.val.2 = d.val.2 := by
  have hk := congrArg (fun v : QSite C L => siteKey C L v.val) h
  change rawKey C L (.xEdge e t) = rawKey C L (.xEdge d t) at hk
  simp only [rawKey] at hk
  split_ifs at hk with ht0 htL
  · omega
  · exact VertexKey.oldQ.inj hk
  · exact (VertexKey.xEdge.inj hk).2.1

def prevDataIndex {L : ℕ} (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) : Fin (L + 1) :=
  ⟨(t : ℕ) - 1, by have := t.isLt; omega⟩

def nextDataIndex {L : ℕ} (t : Fin (L + 1)) (htL : (t : ℕ) < L) : Fin (L + 1) :=
  ⟨(t : ℕ) + 1, by omega⟩

theorem zChainData_param_eq (C : TannerSquares X Q Z F) (L : ℕ) (e : ZEdge C)
    (t s : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) (hsodd : (s : ℕ) % 2 = 1)
    (h : zChainData C L e t htodd = zChainData C L e s hsodd) : t = s := by
  apply Fin.ext
  have hk := congrArg (fun v : QSite C L => siteKey C L v.val) h
  change rawKey C L (.zEdge e t) = rawKey C L (.zEdge e s) at hk
  simp only [rawKey] at hk
  split_ifs at hk
  all_goals first | omega | exact (VertexKey.zEdge.inj hk).2.2

theorem xChainData_param_eq (C : TannerSquares X Q Z F) (L : ℕ) (e : XEdge C)
    (t s : Fin (L + 1)) (htodd : (t : ℕ) % 2 = 1) (hsodd : (s : ℕ) % 2 = 1)
    (h : xChainData C L e t htodd = xChainData C L e s hsodd) : t = s := by
  apply Fin.ext
  have hk := congrArg (fun v : QSite C L => siteKey C L v.val) h
  change rawKey C L (.xEdge e t) = rawKey C L (.xEdge e s) at hk
  simp only [rawKey] at hk
  split_ifs at hk
  all_goals first | omega | exact (VertexKey.xEdge.inj hk).2.2

theorem liftX_strict_face_zero (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2)
    (f : F) (p : Grid L) (hp : StrictInterior p) (v : QSite C L)
    (hv : v.val = site C L (.face f p)) : liftX C L w v = 0 := by
  have hk : siteKey C L v.val = VertexKey.interior f p.1 p.2 := by
    rw [hv, siteKey_site]
    exact strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
  change liftXValue C L w v = 0
  unfold liftXValue
  rw [hk]

theorem liftZ_strict_face_zero (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2)
    (f : F) (p : Grid L) (hp : StrictInterior p) (v : QSite C L)
    (hv : v.val = site C L (.face f p)) : liftZ C L w v = 0 := by
  have hk : siteKey C L v.val = VertexKey.interior f p.1 p.2 := by
    rw [hv, siteKey_site]
    exact strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
  change liftZValue C L w v = 0
  unfold liftZValue
  rw [hk]

open scoped Classical

section FiniteCycles
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- A binary row sum is exactly its incidence-filtered sum. -/
theorem binary_row_sum_filter (H w : Q → F2) :
    (∑ q : Q, H q * w q) = ∑ q ∈ Finset.univ.filter (fun q => H q = 1), w q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : H q = 1
  · simp [h]
  · have hzero : H q = 0 := by
      have hi := f2_indicator_eq (H q)
      simpa only [if_neg h] using hi.symm
    simp [hzero]

theorem subZ_row_sum_filter (C : TannerSquares X Q Z F) (L : ℕ)
    (z : ZSite C L) (a : QSite C L → F2) :
    (∑ v : QSite C L, HZsub C L z v * a v) =
      ∑ v ∈ Finset.univ.filter (fun v => UnitAdj C L z.val v.val), a v := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : UnitAdj C L z.val v.val <;> simp [HZsub, h]

theorem subX_row_sum_filter (C : TannerSquares X Q Z F) (L : ℕ)
    (x : XSite C L) (a : QSite C L → F2) :
    (∑ v : QSite C L, HXsub C L x v * a v) =
      ∑ v ∈ Finset.univ.filter (fun v => UnitAdj C L x.val v.val), a v := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : UnitAdj C L x.val v.val <;> simp [HXsub, h]

/-- The syndrome at an old Z check is exactly the original seed syndrome. -/
theorem liftX_oldZ_syndrome (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (w : Q → F2) (z : Z) :
    (∑ v : QSite C L, HZsub C L ⟨site C L (.oldZ z), rfl⟩ v * liftX C L w v) =
      ∑ q : Q, C.HZ z q * w q := by
  classical
  rw [subZ_row_sum_filter, binary_row_sum_filter]
  symm
  refine Finset.sum_bij (fun q hq => zChainData C L
    ⟨(z, q), (Finset.mem_filter.mp hq).2⟩ (firstStep L hL) (by rfl)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (oldZ_unitAdj_iff C L hL z _).mpr
    exact ⟨⟨(z, q), (Finset.mem_filter.mp hq).2⟩, rfl, rfl⟩
  · intro q hq r hr heq
    exact zChainData_qubit_eq C L _ _ (firstStep L hL) (by rfl) heq
  · intro v hv
    obtain ⟨e, hez, heq⟩ := (oldZ_unitAdj_iff C L hL z v.val).mp (Finset.mem_filter.mp hv).2
    have hinc : C.HZ z e.val.2 = 1 := by simpa only [hez] using e.property
    have hq : e.val.2 ∈ Finset.univ.filter (fun q => C.HZ z q = 1) := by simp [hinc]
    refine ⟨e.val.2, hq, ?_⟩
    apply Subtype.ext
    have hed : e = ⟨(z, e.val.2), hinc⟩ := Subtype.ext (Prod.ext hez rfl)
    change site C L (.zEdge ⟨(z, e.val.2), _⟩ (firstStep L hL)) = v.val
    exact (congrArg (fun d : ZEdge C => site C L (.zEdge d (firstStep L hL))) hed.symm).trans heq.symm
  · intro q hq
    exact (liftX_zChainData C L w ⟨(z, q), (Finset.mem_filter.mp hq).2⟩ (firstStep L hL) (by rfl)).symm

/-- The dual old X-check syndrome also agrees exactly with the seed syndrome. -/
theorem liftZ_oldX_syndrome (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (w : Q → F2) (x : X) :
    (∑ v : QSite C L, HXsub C L ⟨site C L (.oldX x), rfl⟩ v * liftZ C L w v) =
      ∑ q : Q, C.HX x q * w q := by
  classical
  rw [subX_row_sum_filter, binary_row_sum_filter]
  symm
  refine Finset.sum_bij (fun q hq => xChainData C L
    ⟨(x, q), (Finset.mem_filter.mp hq).2⟩ (firstStep L hL) (by rfl)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (oldX_unitAdj_iff C L hL x _).mpr
    exact ⟨⟨(x, q), (Finset.mem_filter.mp hq).2⟩, rfl, rfl⟩
  · intro q hq r hr heq
    exact xChainData_qubit_eq C L _ _ (firstStep L hL) (by rfl) heq
  · intro v hv
    obtain ⟨e, hex, heq⟩ := (oldX_unitAdj_iff C L hL x v.val).mp (Finset.mem_filter.mp hv).2
    have hinc : C.HX x e.val.2 = 1 := by simpa only [hex] using e.property
    have hq : e.val.2 ∈ Finset.univ.filter (fun q => C.HX x q = 1) := by simp [hinc]
    refine ⟨e.val.2, hq, ?_⟩
    apply Subtype.ext
    have hed : e = ⟨(x, e.val.2), hinc⟩ := Subtype.ext (Prod.ext hex rfl)
    change site C L (.xEdge ⟨(x, e.val.2), _⟩ (firstStep L hL)) = v.val
    exact (congrArg (fun d : XEdge C => site C L (.xEdge d (firstStep L hL))) hed.symm).trans heq.symm
  · intro q hq
    exact (liftZ_xChainData C L w ⟨(x, q), (Finset.mem_filter.mp hq).2⟩ (firstStep L hL) (by rfl)).symm


theorem sum_eq_add_of_zero_outside_pair {A : Type*} [Fintype A]
    (f : A → F2) (a b : A) (hab : a ≠ b)
    (hzero : ∀ v : A, v ≠ a → v ≠ b → f v = 0) :
    (∑ v : A, f v) = f a + f b := by
  classical
  have heq : (∑ v ∈ ({a, b} : Finset A), f v) = ∑ v : A, f v := by
    apply Finset.sum_subset (by simp)
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact hzero v hv.1 hv.2
  rw [← heq]
  simp [hab]

/-- Same-chain cancellation gives zero lifted syndrome at each strict Z edge. -/
theorem liftX_Zedge_syndrome_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (w : Q → F2) (z : ZSite C L) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hcheck : z.val = site C L (.zEdge e t)) :
    (∑ v : QSite C L, HZsub C L z v * liftX C L w v) = 0 := by
  classical
  have hpos : 0 < L := by omega
  have hgt : 1 < L := by omega
  have hteven : (t : ℕ) % 2 = 0 := by
    have hc := z.property
    rw [hcheck, level_site] at hc
    simp only [rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hc
    by_contra hp
    simp [hp] at hc
  have hpodd : (prevDataIndex t ht0 : ℕ) % 2 = 1 := by
    simp only [prevDataIndex]
    omega
  have hnodd : (nextDataIndex t htL : ℕ) % 2 = 1 := by
    simp only [nextDataIndex]
    omega
  let a := zChainData C L e (prevDataIndex t ht0) hpodd
  let b := zChainData C L e (nextDataIndex t htL) hnodd
  have hab : a ≠ b := by
    intro h
    have heq := zChainData_param_eq C L e _ _ hpodd hnodd h
    have heqv := congrArg Fin.val heq
    simp only [prevDataIndex, nextDataIndex] at heqv
    omega
  let fval : QSite C L → F2 := fun v => HZsub C L z v * liftX C L w v
  have ha : fval a = w e.val.2 := by
    have hadj : UnitAdj C L z.val a.val := by
      rw [hcheck]
      refine ⟨.zEdge e t, .zEdge e (prevDataIndex t ht0), rfl, rfl, rfl, ?_⟩
      right
      simp only [prevDataIndex]
      omega
    have hH := (HZsub_eq_one_iff C L z a).mpr hadj
    change HZsub C L z a * liftX C L w a = _
    rw [hH]
    simp only [a, liftX_zChainData, one_mul]
  have hb : fval b = w e.val.2 := by
    have hadj : UnitAdj C L z.val b.val := by
      rw [hcheck]
      refine ⟨.zEdge e t, .zEdge e (nextDataIndex t htL), rfl, rfl, rfl, ?_⟩
      left
      rfl
    have hH := (HZsub_eq_one_iff C L z b).mpr hadj
    change HZsub C L z b * liftX C L w b = _
    rw [hH]
    simp only [b, liftX_zChainData, one_mul]
  have hzero (v : QSite C L) (hva : v ≠ a) (hvb : v ≠ b) : fval v = 0 := by
    by_cases hv : UnitAdj C L z.val v.val
    · rw [hcheck] at hv
      rcases (zEdge_unitAdj_iff C L hpos e t ht0 htL v.val).mp hv with
        ⟨s, hts, hvs⟩ | ⟨g, _, _, hvs⟩ | ⟨g, _, _, hvs⟩
      · have hsodd : (s : ℕ) % 2 = 1 := by unfold near at hts; omega
        have hs : s = prevDataIndex t ht0 ∨ s = nextDataIndex t htL := by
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
        · exact (hva (Subtype.ext hvs)).elim
        · exact (hvb (Subtype.ext hvs)).elim
      · have hp : StrictInterior (Fin.rev (firstStep L hpos), Fin.rev t) := by
          simp only [StrictInterior, Fin.val_rev, firstStep]
          omega
        have hz := liftX_strict_face_zero C L w g _ hp v hvs
        simp [fval, hz]
      · have hp : StrictInterior (Fin.rev t, Fin.rev (firstStep L hpos)) := by
          simp only [StrictInterior, Fin.val_rev, firstStep]
          omega
        have hz := liftX_strict_face_zero C L w g _ hp v hvs
        simp [fval, hz]
    · simp [fval, HZsub, hv]
  calc
    _ = fval a + fval b := sum_eq_add_of_zero_outside_pair fval a b hab hzero
    _ = w e.val.2 + w e.val.2 := by rw [ha, hb]
    _ = 0 := CharTwo.add_self_eq_zero _

/-- Same-chain cancellation gives zero lifted syndrome at each strict X edge. -/
theorem liftZ_Xedge_syndrome_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (w : Q → F2) (x : XSite C L) (e : XEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hcheck : x.val = site C L (.xEdge e t)) :
    (∑ v : QSite C L, HXsub C L x v * liftZ C L w v) = 0 := by
  classical
  have hpos : 0 < L := by omega
  have hgt : 1 < L := by omega
  have hteven : (t : ℕ) % 2 = 0 := by
    have hc := x.property
    rw [hcheck, level_site] at hc
    simp only [rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hc
    by_contra hp
    simp [hp] at hc
  have hpodd : (prevDataIndex t ht0 : ℕ) % 2 = 1 := by
    simp only [prevDataIndex]
    omega
  have hnodd : (nextDataIndex t htL : ℕ) % 2 = 1 := by
    simp only [nextDataIndex]
    omega
  let a := xChainData C L e (prevDataIndex t ht0) hpodd
  let b := xChainData C L e (nextDataIndex t htL) hnodd
  have hab : a ≠ b := by
    intro h
    have heq := xChainData_param_eq C L e _ _ hpodd hnodd h
    have heqv := congrArg Fin.val heq
    simp only [prevDataIndex, nextDataIndex] at heqv
    omega
  let fval : QSite C L → F2 := fun v => HXsub C L x v * liftZ C L w v
  have ha : fval a = w e.val.2 := by
    have hadj : UnitAdj C L x.val a.val := by
      rw [hcheck]
      refine ⟨.xEdge e t, .xEdge e (prevDataIndex t ht0), rfl, rfl, rfl, ?_⟩
      right
      simp only [prevDataIndex]
      omega
    have hH := (HXsub_eq_one_iff C L x a).mpr hadj
    change HXsub C L x a * liftZ C L w a = _
    rw [hH]
    simp only [a, liftZ_xChainData, one_mul]
  have hb : fval b = w e.val.2 := by
    have hadj : UnitAdj C L x.val b.val := by
      rw [hcheck]
      refine ⟨.xEdge e t, .xEdge e (nextDataIndex t htL), rfl, rfl, rfl, ?_⟩
      left
      rfl
    have hH := (HXsub_eq_one_iff C L x b).mpr hadj
    change HXsub C L x b * liftZ C L w b = _
    rw [hH]
    simp only [b, liftZ_xChainData, one_mul]
  have hzero (v : QSite C L) (hva : v ≠ a) (hvb : v ≠ b) : fval v = 0 := by
    by_cases hv : UnitAdj C L x.val v.val
    · rw [hcheck] at hv
      rcases (xEdge_unitAdj_iff C L hpos e t ht0 htL v.val).mp hv with
        ⟨s, hts, hvs⟩ | ⟨g, _, _, hvs⟩ | ⟨g, _, _, hvs⟩
      · have hsodd : (s : ℕ) % 2 = 1 := by unfold near at hts; omega
        have hs : s = prevDataIndex t ht0 ∨ s = nextDataIndex t htL := by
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
        · exact (hva (Subtype.ext hvs)).elim
        · exact (hvb (Subtype.ext hvs)).elim
      · have hp : StrictInterior (t, firstStep L hpos) := by
          simp only [StrictInterior, firstStep]
          omega
        have hz := liftZ_strict_face_zero C L w g _ hp v hvs
        simp [fval, hz]
      · have hp : StrictInterior (firstStep L hpos, t) := by
          simp only [StrictInterior, firstStep]
          omega
        have hz := liftZ_strict_face_zero C L w g _ hp v hvs
        simp [fval, hz]
    · simp [fval, HXsub, hv]
  calc
    _ = fval a + fval b := sum_eq_add_of_zero_outside_pair fval a b hab hzero
    _ = w e.val.2 + w e.val.2 := by rw [ha, hb]
    _ = 0 := CharTwo.add_self_eq_zero _



/-- The actual X-sector middle map sends every original Z-cycle to a physical Z-cycle. -/
theorem liftX_preserves_cycles (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hw : ∀ z : Z, (∑ q : Q, C.HZ z q * w q) = 0) :
    ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * liftX C L w v) = 0 := by
  intro z
  rcases zSite_normal_form C L hodd z with
    ⟨oz, hz⟩ | ⟨e, t, ht0, htL, _, hz⟩ | ⟨f, r, hr, _, _, hz⟩
  · have heq : z = ⟨site C L (.oldZ oz), rfl⟩ := Subtype.ext hz
    rw [heq, liftX_oldZ_syndrome C L (by omega)]
    exact hw oz
  · exact liftX_Zedge_syndrome_zero C L w z e t ht0 htL hz
  · exact liftX_Zinterior_syndrome_zero C L hodd w z f r hr hz

/-- The dual middle map sends every original X-cycle to a physical X-cycle. -/
theorem liftZ_preserves_cycles (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hw : ∀ x : X, (∑ q : Q, C.HX x q * w q) = 0) :
    ∀ x : XSite C L, (∑ v : QSite C L, HXsub C L x v * liftZ C L w v) = 0 := by
  intro x
  rcases xSite_normal_form C L hodd x with
    ⟨ox, hx⟩ | ⟨e, t, ht0, htL, _, hx⟩ | ⟨f, r, hr, _, _, hx⟩
  · have heq : x = ⟨site C L (.oldX ox), rfl⟩ := Subtype.ext hx
    rw [heq, liftZ_oldX_syndrome C L (by omega)]
    exact hw ox
  · exact liftZ_Xedge_syndrome_zero C L w x e t ht0 htL hx
  · exact liftZ_Xinterior_syndrome_zero C L hodd w x f r hr hx

/-- Kernel inclusion in the standard finite-matrix linear-map API. -/
theorem liftX_maps_kernel (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.mulVecLin (C.HZ : Matrix Z Q F2)) ≤
      (LinearMap.ker (HZsub C L).mulVecLin).comap (liftX C L) := by
  intro w hw
  change (HZsub C L).mulVec (liftX C L w) = 0
  change Matrix.mulVec (C.HZ : Matrix Z Q F2) w = 0 at hw
  funext z
  exact liftX_preserves_cycles C L hodd w (fun oz => congrFun hw oz) z

theorem liftZ_maps_kernel (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.mulVecLin (C.HX : Matrix X Q F2)) ≤
      (LinearMap.ker (HXsub C L).mulVecLin).comap (liftZ C L) := by
  intro w hw
  change (HXsub C L).mulVec (liftZ C L w) = 0
  change Matrix.mulVec (C.HX : Matrix X Q F2) w = 0 at hw
  funext x
  exact liftZ_preserves_cycles C L hodd w (fun ox => congrFun hw ox) x

/-- The concrete restricted linear map between actual cycle spaces. -/
def liftXOnCycles (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.mulVecLin (C.HZ : Matrix Z Q F2)) →ₗ[F2]
      LinearMap.ker (HZsub C L).mulVecLin where
  toFun w := ⟨liftX C L w.val, liftX_maps_kernel C L hodd w.property⟩
  map_add' u v := Subtype.ext ((liftX C L).map_add u.val v.val)
  map_smul' a u := Subtype.ext ((liftX C L).map_smul a u.val)

theorem liftXOnCycles_injective (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Function.Injective (liftXOnCycles C L hodd) := by
  intro u v h
  apply Subtype.ext
  apply liftX_injective C L
  exact congrArg Subtype.val h

/-- The concrete restricted linear map between actual cycle spaces. -/
def liftZOnCycles (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.ker (Matrix.mulVecLin (C.HX : Matrix X Q F2)) →ₗ[F2]
      LinearMap.ker (HXsub C L).mulVecLin where
  toFun w := ⟨liftZ C L w.val, liftZ_maps_kernel C L hodd w.property⟩
  map_add' u v := Subtype.ext ((liftZ C L).map_add u.val v.val)
  map_smul' a u := Subtype.ext ((liftZ C L).map_smul a u.val)

theorem liftZOnCycles_injective (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Function.Injective (liftZOnCycles C L hodd) := by
  intro u v h
  apply Subtype.ext
  apply liftZ_injective C L
  exact congrArg Subtype.val h

end FiniteCycles
end FractionalDimension.Subdivision