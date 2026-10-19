import FractionalDimension.SubdivisionStabilizerLift
import FractionalDimension.SubdivisionQubitNeighbors

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

/-- Every even point strictly before an X-chain's old-qubit endpoint is an X check. -/
def xChainCheck (C : TannerSquares X Q Z F) (L : ℕ) (e : XEdge C)
    (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) : XSite C L :=
  ⟨site C L (.xEdge e t), by
    change keyLevel (rawKey C L (.xEdge e t)) = 0
    simp only [rawKey, ne_of_lt htL, ↓reduceIte]
    split_ifs <;> simp [keyLevel, hteven]⟩

/-- The dual even incidence-chain check. -/
def zChainCheck (C : TannerSquares X Q Z F) (L : ℕ) (e : ZEdge C)
    (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) : ZSite C L :=
  ⟨site C L (.zEdge e t), by
    change keyLevel (rawKey C L (.zEdge e t)) = 2
    simp only [rawKey, ne_of_lt htL, ↓reduceIte]
    split_ifs <;> simp [keyLevel, hteven]⟩

@[simp] theorem liftChecksX_xChainCheck (C : TannerSquares X Q Z F) (L : ℕ) (c : X → F2)
    (e : XEdge C) (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) :
    liftChecksX C L c (xChainCheck C L e t hteven htL) = c e.val.1 := by
  change xCheckValue C L c _ = _
  simp only [xCheckValue, xChainCheck, siteKey_site, rawKey, ne_of_lt htL, ↓reduceIte]
  split_ifs <;> rfl

@[simp] theorem liftChecksZ_zChainCheck (C : TannerSquares X Q Z F) (L : ℕ) (c : Z → F2)
    (e : ZEdge C) (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) :
    liftChecksZ C L c (zChainCheck C L e t hteven htL) = c e.val.1 := by
  change zCheckValue C L c _ = _
  simp only [zCheckValue, zChainCheck, siteKey_site, rawKey, ne_of_lt htL, ↓reduceIte]
  split_ifs <;> rfl

theorem xChainCheck_original_eq (C : TannerSquares X Q Z F) (L : ℕ) (e d : XEdge C)
    (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L)
    (h : xChainCheck C L e t hteven htL = xChainCheck C L d t hteven htL) : e.val.1 = d.val.1 := by
  have hk := congrArg (fun x : XSite C L => siteKey C L x.val) h
  simp only [xChainCheck, siteKey_site, rawKey, ne_of_lt htL, ↓reduceIte] at hk
  split_ifs at hk with ht0
  · exact VertexKey.oldX.inj hk
  · exact (VertexKey.xEdge.inj hk).1

theorem zChainCheck_original_eq (C : TannerSquares X Q Z F) (L : ℕ) (e d : ZEdge C)
    (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L)
    (h : zChainCheck C L e t hteven htL = zChainCheck C L d t hteven htL) : e.val.1 = d.val.1 := by
  have hk := congrArg (fun z : ZSite C L => siteKey C L z.val) h
  simp only [zChainCheck, siteKey_site, rawKey, ne_of_lt htL, ↓reduceIte] at hk
  split_ifs at hk with ht0
  · exact VertexKey.oldZ.inj hk
  · exact (VertexKey.zEdge.inj hk).1

section FiniteRows
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The old-qubit block of the genuine outer chain identity F1 δ = δ F2. -/
theorem liftChecksX_oldQ_row (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (c : X → F2) (q : Q) :
    (∑ x : XSite C L, HXsub C L x ⟨site C L (.oldQ q), rfl⟩ * liftChecksX C L c x) =
      ∑ x : X, C.HX x q * c x := by
  classical
  have hL : 0 < L := by omega
  have heven : (lastStep L hL : ℕ) % 2 = 0 := by
    simp only [lastStep, Fin.val_rev]
    change (L + 1 - 1 - 1) % 2 = 0
    omega
  have hlL : (lastStep L hL : ℕ) < L := by
    simp only [lastStep, Fin.val_rev]
    change L + 1 - 1 - 1 < L
    omega
  have hsub : (∑ x : XSite C L, HXsub C L x ⟨site C L (.oldQ q), rfl⟩ * liftChecksX C L c x) =
      ∑ x ∈ Finset.univ.filter (fun x : XSite C L => UnitAdj C L x.val (site C L (.oldQ q))),
        liftChecksX C L c x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : UnitAdj C L x.val (site C L (.oldQ q)) <;> simp [HXsub, hx]
  have hseed : (∑ x : X, C.HX x q * c x) =
      ∑ x ∈ Finset.univ.filter (fun x : X => C.HX x q = 1), c x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : C.HX x q = 1
    · simp [hx]
    · have hzero : C.HX x q = 0 := by
        have hi := f2_indicator_eq (C.HX x q)
        simpa only [if_neg hx] using hi.symm
      simp [hzero]
  rw [hsub, hseed]
  symm
  refine Finset.sum_bij (fun x hx => xChainCheck C L
    ⟨(x, q), (Finset.mem_filter.mp hx).2⟩ (lastStep L hL) heven hlL) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply unitAdj_symm C L
    apply (oldQ_unitAdj_iff C L hL q _).mpr
    exact Or.inl ⟨⟨(x, q), (Finset.mem_filter.mp hx).2⟩, rfl, rfl⟩
  · intro x hx y hy heq
    exact xChainCheck_original_eq C L _ _ (lastStep L hL) heven hlL heq
  · intro v hv
    have hvq := unitAdj_symm C L (Finset.mem_filter.mp hv).2
    rcases (oldQ_unitAdj_iff C L hL q v.val).mp hvq with ⟨e, heq, hev⟩ | ⟨d, hdq, hdv⟩
    · have hinc : C.HX e.val.1 q = 1 := by simpa only [heq] using e.property
      have hm : e.val.1 ∈ Finset.univ.filter (fun x => C.HX x q = 1) := by simp [hinc]
      refine ⟨e.val.1, hm, ?_⟩
      apply Subtype.ext
      have hed : e = ⟨(e.val.1, q), hinc⟩ := Subtype.ext (Prod.ext rfl heq)
      change site C L (.xEdge ⟨(e.val.1, q), _⟩ (lastStep L hL)) = v.val
      exact (congrArg (fun d : XEdge C => site C L (.xEdge d (lastStep L hL))) hed.symm).trans hev.symm
    · have hzlevel := (zChainCheck C L d (lastStep L hL) heven hlL).property
      have hxlevel := v.property
      rw [hdv] at hxlevel
      change level C L (site C L (.zEdge d (lastStep L hL))) = 2 at hzlevel
      omega
  · intro x hx
    exact (liftChecksX_xChainCheck C L c ⟨(x, q), (Finset.mem_filter.mp hx).2⟩
      (lastStep L hL) heven hlL).symm

/-- The dual old-qubit block of the genuine outer chain identity. -/
theorem liftChecksZ_oldQ_row (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (c : Z → F2) (q : Q) :
    (∑ x : ZSite C L, HZsub C L x ⟨site C L (.oldQ q), rfl⟩ * liftChecksZ C L c x) =
      ∑ x : Z, C.HZ x q * c x := by
  classical
  have hL : 0 < L := by omega
  have heven : (lastStep L hL : ℕ) % 2 = 0 := by
    simp only [lastStep, Fin.val_rev]
    change (L + 1 - 1 - 1) % 2 = 0
    omega
  have hlL : (lastStep L hL : ℕ) < L := by
    simp only [lastStep, Fin.val_rev]
    change L + 1 - 1 - 1 < L
    omega
  have hsub : (∑ x : ZSite C L, HZsub C L x ⟨site C L (.oldQ q), rfl⟩ * liftChecksZ C L c x) =
      ∑ x ∈ Finset.univ.filter (fun x : ZSite C L => UnitAdj C L x.val (site C L (.oldQ q))),
        liftChecksZ C L c x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : UnitAdj C L x.val (site C L (.oldQ q)) <;> simp [HZsub, hx]
  have hseed : (∑ x : Z, C.HZ x q * c x) =
      ∑ x ∈ Finset.univ.filter (fun x : Z => C.HZ x q = 1), c x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : C.HZ x q = 1
    · simp [hx]
    · have hzero : C.HZ x q = 0 := by
        have hi := f2_indicator_eq (C.HZ x q)
        simpa only [if_neg hx] using hi.symm
      simp [hzero]
  rw [hsub, hseed]
  symm
  refine Finset.sum_bij (fun x hx => zChainCheck C L
    ⟨(x, q), (Finset.mem_filter.mp hx).2⟩ (lastStep L hL) heven hlL) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply unitAdj_symm C L
    apply (oldQ_unitAdj_iff C L hL q _).mpr
    exact Or.inr ⟨⟨(x, q), (Finset.mem_filter.mp hx).2⟩, rfl, rfl⟩
  · intro x hx y hy heq
    exact zChainCheck_original_eq C L _ _ (lastStep L hL) heven hlL heq
  · intro v hv
    have hvq := unitAdj_symm C L (Finset.mem_filter.mp hv).2
    rcases ((oldQ_unitAdj_iff C L hL q v.val).mp hvq).symm with ⟨e, heq, hev⟩ | ⟨d, hdq, hdv⟩
    · have hinc : C.HZ e.val.1 q = 1 := by simpa only [heq] using e.property
      have hm : e.val.1 ∈ Finset.univ.filter (fun x => C.HZ x q = 1) := by simp [hinc]
      refine ⟨e.val.1, hm, ?_⟩
      apply Subtype.ext
      have hed : e = ⟨(e.val.1, q), hinc⟩ := Subtype.ext (Prod.ext rfl heq)
      change site C L (.zEdge ⟨(e.val.1, q), _⟩ (lastStep L hL)) = v.val
      exact (congrArg (fun d : ZEdge C => site C L (.zEdge d (lastStep L hL))) hed.symm).trans hev.symm
    · have hzlevel := (xChainCheck C L d (lastStep L hL) heven hlL).property
      have hxlevel := v.property
      rw [hdv] at hxlevel
      change level C L (site C L (.xEdge d (lastStep L hL))) = 0 at hzlevel
      omega
  · intro x hx
    exact (liftChecksZ_zChainCheck C L c ⟨(x, q), (Finset.mem_filter.mp hx).2⟩
      (lastStep L hL) heven hlL).symm

end FiniteRows
end FractionalDimension.Subdivision