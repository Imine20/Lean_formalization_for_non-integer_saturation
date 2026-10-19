import FractionalDimension.SubdivisionCheckRelationSteps
import FractionalDimension.SubdivisionLiftWeight

/-!
# Actual boundary normal form after strict-edge and interior cleaning

A physical X cycle with zero strict X-spoke and strict mixed-interior data is
exactly F1 of its old-qubit restriction. Its opposite incidence chains are
forced constant by actual row syndromes, without a path or orthogonality input.
-/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Once strict face data vanish, an actual Z-spoke check syndrome is precisely
the sum of its two genuine neighboring odd chain data values. -/
theorem boundary_Xcycle_Zchain_pair (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2)
    (hface : ∀ (f : F) (p : Grid L), StrictInterior p →
      ∀ v : QSite C L, v.val = site C L (.face f p) → w v = 0)
    (z : ZSite C L) (e : ZEdge C) (t : Fin (L + 1))
    (ht0 : 0 < t.val) (htL : t.val < L) (hteven : t.val % 2 = 0)
    (hcheck : z.val = site C L (.zEdge e t)) :
    (∑ v : QSite C L, HZsub C L z v * w v) =
      w (zChainData C L e (prevDataIndex t ht0) (by simp only [prevDataIndex]; omega)) +
      w (zChainData C L e (nextDataIndex t htL) (by simp only [nextDataIndex]; omega)) := by
  classical
  have hpos : 0 < L := by omega
  have hgt : 1 < L := by omega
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
  let fval : QSite C L → F2 := fun v => HZsub C L z v * w v
  have ha : fval a = w a := by
    have hadj : UnitAdj C L z.val a.val := by
      rw [hcheck]
      refine ⟨.zEdge e t, .zEdge e (prevDataIndex t ht0), rfl, rfl, rfl, ?_⟩
      right
      simp only [prevDataIndex]
      omega
    have hH := (HZsub_eq_one_iff C L z a).mpr hadj
    change HZsub C L z a * w a = _
    rw [hH]
    simp only [one_mul]
  have hb : fval b = w b := by
    have hadj : UnitAdj C L z.val b.val := by
      rw [hcheck]
      refine ⟨.zEdge e t, .zEdge e (nextDataIndex t htL), rfl, rfl, rfl, ?_⟩
      left
      rfl
    have hH := (HZsub_eq_one_iff C L z b).mpr hadj
    change HZsub C L z b * w b = _
    rw [hH]
    simp only [one_mul]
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
        have hz := hface g _ hp v hvs
        simp [fval, hz]
      · have hp : StrictInterior (Fin.rev t, Fin.rev (firstStep L hpos)) := by
          simp only [StrictInterior, Fin.val_rev, firstStep]
          omega
        have hz := hface g _ hp v hvs
        simp [fval, hz]
    · simp [fval, HZsub, hv]
  calc
    _ = fval a + fval b := sum_eq_add_of_zero_outside_pair fval a b hab hzero
    _ = w a + w b := by rw [ha, hb]


/-- The remaining odd Z-chain values of a genuine X cycle all equal the value
at the same original old qubit endpoint. -/
theorem boundary_Xcycle_Zchain_const (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hcycle : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hface : ∀ (f : F) (p : Grid L), StrictInterior p →
      ∀ v : QSite C L, v.val = site C L (.face f p) → w v = 0)
    (e : ZEdge C) (t : Fin (L + 1)) (htodd : t.val % 2 = 1) :
    w (zChainData C L e t htodd) = w ⟨site C L (.oldQ e.val.2), rfl⟩ := by
  classical
  have hL0 : L ≠ 0 := by omega
  have haux : ∀ n : ℕ, ∀ s : Fin (L + 1), L - s.val = n →
      ∀ hs : s.val % 2 = 1,
      w (zChainData C L e s hs) = w ⟨site C L (.oldQ e.val.2), rfl⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hsn hs
      have hsle : s.val ≤ L := Nat.le_of_lt_succ s.isLt
      have hs0 : 0 < s.val := by omega
      by_cases hsL : s.val = L
      · have he : zChainData C L e s hs = ⟨site C L (.oldQ e.val.2), rfl⟩ := by
          apply Subtype.ext
          apply (site_eq_iff_key_eq C L _ _).mpr
          simp [rawKey, hsL, hL0]
        rw [he]
      · have hs2 : s.val + 2 ≤ L := by omega
        let mid : Fin (L + 1) := ⟨s.val + 1, by omega⟩
        have hm0 : 0 < mid.val := by dsimp [mid]; omega
        have hmL : mid.val < L := by dsimp [mid]; omega
        have hmeven : mid.val % 2 = 0 := by dsimp [mid]; omega
        let z := zChainCheck C L e mid hmeven hmL
        let nxt := nextDataIndex mid hmL
        have hnodd : nxt.val % 2 = 1 := by dsimp [nxt, nextDataIndex, mid]; omega
        have hpodd : (prevDataIndex mid hm0).val % 2 = 1 := by
          dsimp [prevDataIndex, mid]; omega
        have hprev : prevDataIndex mid hm0 = s := by
          apply Fin.ext
          simp [prevDataIndex, mid]
        have hpair := boundary_Xcycle_Zchain_pair C L w hface z e mid hm0 hmL hmeven rfl
        have heq := binary_eq_of_add_eq_zero _ _ (hpair.symm.trans (hcycle z))
        have hleft : w (zChainData C L e (prevDataIndex mid hm0) hpodd) =
            w (zChainData C L e s hs) := by
          apply congrArg w
          apply Subtype.ext
          exact congrArg (fun r : Fin (L + 1) => site C L (.zEdge e r)) hprev
        have hn : L - nxt.val < n := by dsimp [nxt, nextDataIndex, mid]; omega
        exact hleft.symm.trans (heq.trans (ih (L - nxt.val) hn nxt rfl hnodd))
  exact haux (L - t.val) t rfl htodd

/-- The exact canonical X normal form on all physical QSite, not just named
face data or a new padded type. -/
theorem boundary_Xcycle_normal_form (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hcycle : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hedge : ∀ (e : XEdge C) (t : Fin (L + 1)), 0 < t.val → t.val < L →
      ∀ htodd : t.val % 2 = 1, w (xChainData C L e t htodd) = 0)
    (hface : ∀ (f : F) (p : Grid L), StrictInterior p →
      ∀ v : QSite C L, v.val = site C L (.face f p) → w v = 0) :
    w = liftX C L (fun q => w ⟨site C L (.oldQ q), rfl⟩) := by
  funext v
  obtain ⟨a, rfl⟩ := qCountSite_surjective C L hodd v
  rw [liftX_qCount_value]
  rcases a with q | ⟨e, t⟩ | ⟨e, t⟩ | ⟨f, r⟩
  · rfl
  · exact hedge e t.val t.property.1 t.property.2.1 t.property.2.2
  · exact boundary_Xcycle_Zchain_const C L hodd w hcycle hface e t.val t.property.2.2
  · exact hface f (countInteriorGrid r) (countInteriorGrid_strict r) _ rfl

/-- The exact old-qubit restriction obtained by the normal form is a cycle of
the original seed HZ matrix. -/
theorem boundary_Xcycle_seed_cycle (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hcycle : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hedge : ∀ (e : XEdge C) (t : Fin (L + 1)), 0 < t.val → t.val < L →
      ∀ htodd : t.val % 2 = 1, w (xChainData C L e t htodd) = 0)
    (hface : ∀ (f : F) (p : Grid L), StrictInterior p →
      ∀ v : QSite C L, v.val = site C L (.face f p) → w v = 0) :
    ∀ z : Z, (∑ q : Q, C.HZ z q * w ⟨site C L (.oldQ q), rfl⟩) = 0 := by
  have he := boundary_Xcycle_normal_form C L hodd w hcycle hedge hface
  intro z
  have h := hcycle ⟨site C L (.oldZ z), rfl⟩
  conv at h => lhs; arg 2; ext v; rw [congrFun he v]
  rw [liftX_oldZ_syndrome C L (by omega)] at h
  exact h

end FractionalDimension.Subdivision
