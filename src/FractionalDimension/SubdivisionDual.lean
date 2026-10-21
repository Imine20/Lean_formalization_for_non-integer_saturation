import FractionalDimension.SubdivisionLiftWeight

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

def dualSquares (C : TannerSquares X Q Z F) : TannerSquares Z Q X F where
  HX := C.HZ
  HZ := C.HX
  x := C.z
  z := C.x
  q0 := C.q1
  q1 := C.q0
  q_ne f := (C.q_ne f).symm
  xq0 := C.zq1
  xq1 := C.zq0
  zq0 := C.xq1
  zq1 := C.xq0

@[simp] theorem dualSquares_dualSquares (C : TannerSquares X Q Z F) :
    dualSquares (dualSquares C) = C := rfl

def rawDual (C : TannerSquares X Q Z F) (L : ℕ) :
    RawVertex C L → RawVertex (dualSquares C) L
  | .oldX x => .oldZ x
  | .oldQ q => .oldQ q
  | .oldZ z => .oldX z
  | .xEdge e t => .zEdge e t
  | .zEdge e t => .xEdge e t
  | .face f p => .face f (Fin.rev p.1, Fin.rev p.2)

@[simp] theorem rawDual_involution (C : TannerSquares X Q Z F) (L : ℕ)
    (v : RawVertex C L) : rawDual (dualSquares C) L (rawDual C L v) = v := by
  cases v <;> simp [rawDual]

def keyDual (L : ℕ) : VertexKey X Q Z F → VertexKey Z Q X F
  | .oldX x => .oldZ x
  | .oldQ q => .oldQ q
  | .oldZ z => .oldX z
  | .xEdge x q t => .zEdge x q t
  | .zEdge z q t => .xEdge z q t
  | .interior f u v => .interior f (L-u) (L-v)

theorem faceKey_dual (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (f : F) (u v : ℕ) (hu : u ≤ L) (hv : v ≤ L) :
    faceKey (dualSquares C) L f (L-u) (L-v) = keyDual L (faceKey C L f u v) := by
  have hL0 : L ≠ 0 := by omega
  have h0L : 0 ≠ L := by omega
  have huu : L - (L-u) = u := by omega
  have hvv : L - (L-v) = v := by omega
  have hu0 : L - u = 0 ↔ u = L := by omega
  have hv0 : L - v = 0 ↔ v = L := by omega
  have huL : L - u = L ↔ u = 0 := by omega
  have hvL : L - v = L ↔ v = 0 := by omega
  simp only [faceKey, hu0, hv0, huL, hvL, huu, hvv,
    dualSquares]
  by_cases a : u = 0 <;> by_cases b : u = L <;>
    by_cases c : v = 0 <;> by_cases d : v = L <;>
    simp_all [keyDual]

theorem rawKey_rawDual (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (v : RawVertex C L) :
    rawKey (dualSquares C) L (rawDual C L v) = keyDual L (rawKey C L v) := by
  cases v with
  | oldX x => rfl
  | oldQ q => rfl
  | oldZ z => rfl
  | xEdge e t => simp only [rawDual, rawKey]; split_ifs <;> rfl
  | zEdge e t => simp only [rawDual, rawKey]; split_ifs <;> rfl
  | face f p =>
    simpa only [rawDual, rawKey, Fin.val_rev, Nat.add_sub_add_right] using
      faceKey_dual C L hL f p.1 p.2 (by omega) (by omega)

def siteDual (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L) :
    Site C L → Site (dualSquares C) L :=
  Quotient.map (rawDual C L) (by
    intro a b h
    change rawKey (dualSquares C) L (rawDual C L a) =
      rawKey (dualSquares C) L (rawDual C L b)
    rw [rawKey_rawDual C L hL, rawKey_rawDual C L hL]
    exact congrArg (keyDual L) h)

@[simp] theorem siteDual_site (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (a : RawVertex C L) : siteDual C L hL (site C L a) =
      site (dualSquares C) L (rawDual C L a) := rfl

@[simp] theorem siteDual_involution (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (a : Site C L) : siteDual (dualSquares C) L hL (siteDual C L hL a) = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change site C L (rawDual (dualSquares C) L (rawDual C L a)) = site C L a
    rw [rawDual_involution]

def siteDualEquiv (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L) :
    Site C L ≃ Site (dualSquares C) L where
  toFun := siteDual C L hL
  invFun := siteDual (dualSquares C) L hL
  left_inv := siteDual_involution C L hL
  right_inv := siteDual_involution (dualSquares C) L hL

theorem siteKey_siteDual (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (v : Site C L) : siteKey (dualSquares C) L (siteDual C L hL v) =
      keyDual L (siteKey C L v) := by
  induction v using Quotient.inductionOn with
  | _ a => exact rawKey_rawDual C L hL a

theorem keyLevel_le_two (k : VertexKey X Q Z F) : keyLevel k ≤ 2 := by
  cases k <;> simp only [keyLevel, gridLevel] <;> (try split_ifs) <;> omega

theorem rawDual_level (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (a : RawVertex C L) :
    keyLevel (rawKey (dualSquares C) L (rawDual C L a)) + keyLevel (rawKey C L a) = 2 := by
  cases a with
  | oldX x => rfl
  | oldQ q => rfl
  | oldZ z => rfl
  | xEdge e t =>
    simp only [rawDual, rawKey]
    split_ifs <;> simp only [keyLevel]
    all_goals (try split_ifs) <;> omega
  | zEdge e t =>
    simp only [rawDual, rawKey]
    split_ifs <;> simp only [keyLevel]
    all_goals (try split_ifs) <;> omega
  | face f p =>
    simp only [rawDual, rawKey]
    rw [faceKey_level (dualSquares C) L hodd f _ _ (by omega) (by omega),
      faceKey_level C L hodd f _ _ (by omega) (by omega)]
    have hu := p.1.isLt
    have hv := p.2.isLt
    simp only [Fin.val_rev, gridLevel]
    split_ifs <;> omega

theorem siteDual_level (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (v : Site C L) :
    level (dualSquares C) L (siteDual C L (by omega) v) + level C L v = 2 := by
  induction v using Quotient.inductionOn with
  | _ a => exact rawDual_level C L hodd a

def xSiteDualEquiv (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    XSite C L ≃ ZSite (dualSquares C) L :=
  (siteDualEquiv C L (by omega)).subtypeEquiv (by
    intro v
    have h := siteDual_level C L hodd v
    change level C L v = 0 ↔ level (dualSquares C) L (siteDual C L (by omega) v) = 2
    omega)

def zSiteDualEquiv (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    ZSite C L ≃ XSite (dualSquares C) L :=
  (siteDualEquiv C L (by omega)).subtypeEquiv (by
    intro v
    have h := siteDual_level C L hodd v
    change level C L v = 2 ↔ level (dualSquares C) L (siteDual C L (by omega) v) = 0
    omega)

def qSiteDualEquiv (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    QSite C L ≃ QSite (dualSquares C) L :=
  (siteDualEquiv C L (by omega)).subtypeEquiv (by
    intro v
    have h := siteDual_level C L hodd v
    change level C L v = 1 ↔ level (dualSquares C) L (siteDual C L (by omega) v) = 1
    omega)

theorem gridAdj_rev_iff (L : ℕ) (p q : Grid L) :
    gridAdj (Fin.rev p.1, Fin.rev p.2) (Fin.rev q.1, Fin.rev q.2) ↔ gridAdj p q := by
  have hp := p.1.isLt
  have hp' := p.2.isLt
  have hq := q.1.isLt
  have hq' := q.2.isLt
  simp only [gridAdj, near, Fin.val_rev, Fin.ext_iff]
  omega

theorem rawUnitAdj_rawDual_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (a b : RawVertex C L) :
    rawUnitAdj (dualSquares C) L (rawDual C L a) (rawDual C L b) ↔ rawUnitAdj C L a b := by
  cases a <;> cases b <;> simp [rawDual, rawUnitAdj, gridAdj_rev_iff] <;>
    exact fun _ => Iff.rfl

theorem unitAdj_siteDual_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (v w : Site C L) :
    UnitAdj (dualSquares C) L (siteDual C L hL v) (siteDual C L hL w) ↔ UnitAdj C L v w := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨rawDual (dualSquares C) L a, rawDual (dualSquares C) L b, ?_, ?_, ?_⟩
    · have h := congrArg (siteDual (dualSquares C) L hL) ha
      simpa using h
    · have h := congrArg (siteDual (dualSquares C) L hL) hb
      simpa using h
    · exact (rawUnitAdj_rawDual_iff (dualSquares C) L a b).mpr hab
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨rawDual C L a, rawDual C L b, ?_, ?_, ?_⟩
    · simpa using congrArg (siteDual C L hL) ha
    · simpa using congrArg (siteDual C L hL) hb
    · exact (rawUnitAdj_rawDual_iff C L a b).mpr hab

theorem HXsub_dual (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (x : XSite C L) (q : QSite C L) :
    HXsub C L x q = HZsub (dualSquares C) L (xSiteDualEquiv C L hodd x)
      (qSiteDualEquiv C L hodd q) := by
  classical
  change (if UnitAdj C L x.val q.val then (1 : F2) else 0) =
    (if UnitAdj (dualSquares C) L (siteDual C L (by omega) x.val) (siteDual C L (by omega) q.val) then 1 else 0)
  rw [unitAdj_siteDual_iff]

theorem HZsub_dual (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (z : ZSite C L) (q : QSite C L) :
    HZsub C L z q = HXsub (dualSquares C) L (zSiteDualEquiv C L hodd z)
      (qSiteDualEquiv C L hodd q) := by
  classical
  change (if UnitAdj C L z.val q.val then (1 : F2) else 0) =
    (if UnitAdj (dualSquares C) L (siteDual C L (by omega) z.val) (siteDual C L (by omega) q.val) then 1 else 0)
  rw [unitAdj_siteDual_iff]

/-- Reindex an actual physical binary word through the quotient equivalence. -/
def dualWord (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) : QSite (dualSquares C) L → F2 :=
  fun q => w ((qSiteDualEquiv C L hodd).symm q)

@[simp] theorem dualWord_apply (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) (q : QSite C L) :
    dualWord C L hodd w (qSiteDualEquiv C L hodd q) = w q := by
  simp [dualWord]

theorem dualWord_liftZ (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) : dualWord C L hodd (liftZ C L w) = liftX (dualSquares C) L w := by
  funext v
  obtain ⟨q, rfl⟩ := (qSiteDualEquiv C L hodd).surjective v
  rw [dualWord_apply]
  change liftZValue C L w q = liftXValue (dualSquares C) L w _
  unfold liftZValue liftXValue
  have hk : siteKey (dualSquares C) L (qSiteDualEquiv C L hodd q).val =
      keyDual L (siteKey C L q.val) := siteKey_siteDual C L (by omega) q.val
  rw [hk]
  cases siteKey C L q.val <;> rfl

theorem dualWord_liftX (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) : dualWord C L hodd (liftX C L w) = liftZ (dualSquares C) L w := by
  funext v
  obtain ⟨q, rfl⟩ := (qSiteDualEquiv C L hodd).surjective v
  rw [dualWord_apply]
  change liftXValue C L w q = liftZValue (dualSquares C) L w _
  unfold liftXValue liftZValue
  have hk : siteKey (dualSquares C) L (qSiteDualEquiv C L hodd q).val =
      keyDual L (siteKey C L q.val) := siteKey_siteDual C L (by omega) q.val
  rw [hk]
  cases siteKey C L q.val <;> rfl

theorem binaryWordWeight_reindex {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (w : A → F2) :
    binaryWordWeight (fun b => w (e.symm b)) = binaryWordWeight w := by
  classical
  rw [binaryWordWeight_eq_sum, binaryWordWeight_eq_sum]
  exact e.symm.sum_comp (fun a => if w a ≠ 0 then 1 else 0)

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

theorem dualWord_weight (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) : binaryWordWeight (dualWord C L hodd w) = binaryWordWeight w :=
  binaryWordWeight_reindex (qSiteDualEquiv C L hodd) w

noncomputable def finQSiteDualEquiv (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) :
    Fin (Fintype.card (QSite C L)) ≃ Fin (Fintype.card (QSite (dualSquares C) L)) :=
  (Fintype.equivFin (QSite C L)).symm.trans
    ((qSiteDualEquiv C L hodd).trans (Fintype.equivFin (QSite (dualSquares C) L)))

/-- Genuine Pauli sector exchange and physical qubit reindexing. -/
noncomputable def dualPauli (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (p : Pauli (Fintype.card (QSite C L))) :
    Pauli (Fintype.card (QSite (dualSquares C) L)) :=
  (fun i => p.2 ((finQSiteDualEquiv C L hodd).symm i),
   fun i => p.1 ((finQSiteDualEquiv C L hodd).symm i))

theorem dualPauli_weight (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (p : Pauli (Fintype.card (QSite C L))) :
    pauliWeight (dualPauli C L hodd p) = pauliWeight p := by
  classical
  unfold pauliWeight
  apply Finset.card_equiv (finQSiteDualEquiv C L hodd).symm
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonidentityAt, dualPauli]
  constructor
  · intro hi
    have hp := (Finset.mem_filter.mp hi).2
    change p.2 ((finQSiteDualEquiv C L hodd).symm i) ≠ 0 ∨
      p.1 ((finQSiteDualEquiv C L hodd).symm i) ≠ 0 at hp
    exact hp.symm
  · intro hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change p.2 ((finQSiteDualEquiv C L hodd).symm i) ≠ 0 ∨
      p.1 ((finQSiteDualEquiv C L hodd).symm i) ≠ 0
    exact hi.symm

theorem dual_HZ_mulVec (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) (x : XSite C L) :
    (HZsub (dualSquares C) L).mulVec (dualWord C L hodd w) (xSiteDualEquiv C L hodd x) =
      (HXsub C L).mulVec w x := by
  classical
  change (∑ q, HZsub (dualSquares C) L (xSiteDualEquiv C L hodd x) q *
    dualWord C L hodd w q) = ∑ q, HXsub C L x q * w q
  rw [← (qSiteDualEquiv C L hodd).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  rw [dualWord_apply, ← HXsub_dual]

theorem dual_HX_mulVec (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) (z : ZSite C L) :
    (HXsub (dualSquares C) L).mulVec (dualWord C L hodd w) (zSiteDualEquiv C L hodd z) =
      (HZsub C L).mulVec w z := by
  classical
  change (∑ q, HXsub (dualSquares C) L (zSiteDualEquiv C L hodd z) q *
    dualWord C L hodd w q) = ∑ q, HZsub C L z q * w q
  rw [← (qSiteDualEquiv C L hodd).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  rw [dualWord_apply, ← HZsub_dual]

theorem dual_HZ_kernel_iff (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) :
    (HZsub (dualSquares C) L).mulVec (dualWord C L hodd w) = 0 ↔
      (HXsub C L).mulVec w = 0 := by
  constructor
  · intro h
    funext x
    simpa [← dual_HZ_mulVec C L hodd w x] using congrFun h (xSiteDualEquiv C L hodd x)
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := (xSiteDualEquiv C L hodd).surjective y
    rw [dual_HZ_mulVec, h]
    rfl

theorem dual_HX_kernel_iff (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) :
    (HXsub (dualSquares C) L).mulVec (dualWord C L hodd w) = 0 ↔
      (HZsub C L).mulVec w = 0 := by
  constructor
  · intro h
    funext z
    simpa [← dual_HX_mulVec C L hodd w z] using congrFun h (zSiteDualEquiv C L hodd z)
  · intro h
    funext y
    obtain ⟨z, rfl⟩ := (zSiteDualEquiv C L hodd).surjective y
    rw [dual_HX_mulVec, h]
    rfl

end Finite
end FractionalDimension.Subdivision
