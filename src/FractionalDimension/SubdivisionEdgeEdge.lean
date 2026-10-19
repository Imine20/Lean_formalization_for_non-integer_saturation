import FractionalDimension.SubdivisionBoundaryLocalization
import FractionalDimension.SubdivisionUniquePath
import FractionalDimension.SubdivisionOldInterior

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

def lastStep (L : ℕ) (hL : 0 < L) : Fin (L + 1) := Fin.rev (firstStep L hL)

/-- Opposite original incidence chains intersect only at their common old qubit. -/
theorem xEdge_zEdge_site_eq_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : XEdge C) (d : ZEdge C) (t s : Fin (L + 1)) :
    site C L (.xEdge e t) = site C L (.zEdge d s) ↔
      (t : ℕ) = L ∧ (s : ℕ) = L ∧ e.val.2 = d.val.2 := by
  rw [site_eq_iff_key_eq]
  simp only [rawKey]
  split_ifs with ht0 htL hs0 hsL
  all_goals try simp_all
  all_goals omega

/-- An original X incidence chain never contains a strict named-face interior. -/
theorem xEdge_site_ne_interior (C : TannerSquares X Q Z F) (L : ℕ)
    (e : XEdge C) (t : Fin (L + 1)) (f : F) (p : Grid L) (hp : StrictInterior p) :
    site C L (.xEdge e t) ≠ site C L (.face f p) := by
  intro h
  have hk := (site_eq_iff_key_eq C L _ _).mp h
  rw [show rawKey C L (.face f p) = VertexKey.interior f p.1 p.2 from
    strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2] at hk
  dsimp only [rawKey] at hk
  split_ifs at hk

/-- An original Z incidence chain never contains a strict named-face interior. -/
theorem zEdge_site_ne_interior (C : TannerSquares X Q Z F) (L : ℕ)
    (e : ZEdge C) (t : Fin (L + 1)) (f : F) (p : Grid L) (hp : StrictInterior p) :
    site C L (.zEdge e t) ≠ site C L (.face f p) := by
  intro h
  have hk := (site_eq_iff_key_eq C L _ _).mp h
  rw [show rawKey C L (.face f p) = VertexKey.interior f p.1 p.2 from
    strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2] at hk
  dsimp only [rawKey] at hk
  split_ifs at hk

/-- The last chain point is one unit before the old qubit endpoint. -/
theorem near_lastStep_last (L : ℕ) (hL : 0 < L) : near (lastStep L hL) (Fin.last L) := by
  simp only [near, lastStep, Fin.val_rev, Fin.val_last]
  change L + 1 - 1 - 1 + 1 = L ∨ L + 1 = L + 1 - 1 - 1
  omega

theorem lastStep_strict (L : ℕ) (hL : 1 < L) :
    0 < (lastStep L (by omega) : ℕ) ∧ (lastStep L (by omega) : ℕ) < L := by
  simp only [lastStep, Fin.val_rev]
  change 0 < L + 1 - 1 - 1 ∧ L + 1 - 1 - 1 < L
  omega

/-- The inward corner on either end of a named square is a genuine interior point. -/
theorem inward_corner_strict (L : ℕ) (hL : 1 < L) :
    StrictInterior (lastStep L (by omega), firstStep L (by omega)) ∧
      StrictInterior (firstStep L (by omega), lastStep L (by omega)) := by
  obtain ⟨hl0, hlL⟩ := lastStep_strict L hL
  exact ⟨⟨hl0, hlL, by change 0 < 1; omega, by change 1 < L; exact hL⟩,
    ⟨by change 0 < 1; omega, by change 1 < L; exact hL, hl0, hlL⟩⟩

/-- Inward neighbor from a strict X-side point, indexed by the old qubit corner. -/
def XInward (L : ℕ) (hL : 0 < L) (t : Fin (L + 1)) (i : Fin 2) : Grid L :=
  if i = 0 then (t, firstStep L hL) else (firstStep L hL, t)

/-- Inward neighbor from a strict Z-side point, indexed by the same old corner. -/
def ZInward (L : ℕ) (hL : 0 < L) (t : Fin (L + 1)) (i : Fin 2) : Grid L :=
  if i = 0 then (lastStep L hL, Fin.rev t) else (Fin.rev t, lastStep L hL)

theorem XInward_strict (L : ℕ) (hL : 1 < L) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (i : Fin 2) :
    StrictInterior (XInward L (by omega) t i) := by
  fin_cases i <;> simp only [XInward] <;>
    exact ⟨by first | exact ht0 | change 0 < 1; omega,
      by first | exact htL | change 1 < L; exact hL,
      by first | exact ht0 | change 0 < 1; omega,
      by first | exact htL | change 1 < L; exact hL⟩

theorem ZInward_strict (L : ℕ) (hL : 1 < L) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) (i : Fin 2) :
    StrictInterior (ZInward L (by omega) t i) := by
  have hr0 : 0 < (Fin.rev t : ℕ) := by simp only [Fin.val_rev]; omega
  have hrL : (Fin.rev t : ℕ) < L := by simp only [Fin.val_rev]; omega
  obtain ⟨hs0, hsL⟩ := lastStep_strict L hL
  fin_cases i <;> simp only [ZInward] <;>
    exact ⟨by first | exact hs0 | exact hr0, by first | exact hsL | exact hrL,
      by first | exact hs0 | exact hr0, by first | exact hsL | exact hrL⟩

/-- Inward X/Z neighbors coincide only at the same old corner of the same face,
when both source checks are one step from that original qubit. -/
theorem inward_sites_eq_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hL : 1 < L) (f g : F) (t s : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (_hs0 : 0 < (s : ℕ)) (hsL : (s : ℕ) < L) (i j : Fin 2) :
    site C L (.face f (XInward L (by omega) t i)) =
      site C L (.face g (ZInward L (by omega) s j)) ↔
      f = g ∧ i = j ∧ t = lastStep L (by omega) ∧ s = lastStep L (by omega) := by
  rw [interior_site_eq_face_iff C L f g _ _ (XInward_strict L hL t ht0 htL i)]
  fin_cases i <;> fin_cases j <;>
    simp [XInward, ZInward, Prod.mk.injEq, Fin.ext_iff, lastStep, firstStep] <;> omega

/-- Compact corner-indexed form of the exact X-edge neighbor classification. -/
theorem xEdge_unitAdj_corner_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (w : Site C L) : UnitAdj C L (site C L (.xEdge e t)) w ↔
      (∃ s : Fin (L + 1), near t s ∧ w = site C L (.xEdge e s)) ∨
      ∃ f : F, ∃ i : Fin 2, C.x f = e.val.1 ∧ qCorner C f i = e.val.2 ∧
        w = site C L (.face f (XInward L hL t i)) := by
  rw [xEdge_unitAdj_iff C L hL e t ht0 htL w]
  constructor
  · rintro (h | ⟨f, hx, hq, hw⟩ | ⟨f, hx, hq, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f, 0, hx, hq, hw⟩
    · exact Or.inr ⟨f, 1, hx, hq, hw⟩
  · rintro (h | ⟨f, i, hx, hq, hw⟩)
    · exact Or.inl h
    · fin_cases i
      · exact Or.inr (Or.inl ⟨f, hx, hq, hw⟩)
      · exact Or.inr (Or.inr ⟨f, hx, hq, hw⟩)

/-- Compact corner-indexed form of the exact Z-edge neighbor classification. -/
theorem zEdge_unitAdj_corner_iff (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (w : Site C L) : UnitAdj C L (site C L (.zEdge e t)) w ↔
      (∃ s : Fin (L + 1), near t s ∧ w = site C L (.zEdge e s)) ∨
      ∃ f : F, ∃ i : Fin 2, C.z f = e.val.1 ∧ qCorner C f i = e.val.2 ∧
        w = site C L (.face f (ZInward L hL t i)) := by
  rw [zEdge_unitAdj_iff C L hL e t ht0 htL w]
  constructor
  · rintro (h | ⟨f, hx, hq, hw⟩ | ⟨f, hx, hq, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f, 0, hx, hq, hw⟩
    · exact Or.inr ⟨f, 1, hx, hq, hw⟩
  · rintro (h | ⟨f, i, hx, hq, hw⟩)
    · exact Or.inl h
    · fin_cases i
      · exact Or.inr (Or.inl ⟨f, hx, hq, hw⟩)
      · exact Or.inr (Or.inr ⟨f, hx, hq, hw⟩)
theorem xEdge_last_site (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : XEdge C) : site C L (.xEdge e (Fin.last L)) = site C L (.oldQ e.val.2) := by
  simp [site_eq_iff_key_eq, rawKey, ne_of_gt hL]

theorem zEdge_last_site (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (e : ZEdge C) : site C L (.zEdge e (Fin.last L)) = site C L (.oldQ e.val.2) := by
  simp [site_eq_iff_key_eq, rawKey, ne_of_gt hL]

theorem near_to_last_eq_lastStep (L : ℕ) (hL : 0 < L) (t : Fin (L + 1))
    (htL : (t : ℕ) < L) (h : near t (Fin.last L)) : t = lastStep L hL := by
  apply Fin.ext
  simp only [lastStep, Fin.val_rev]
  change (t : ℕ) = L + 1 - 1 - 1
  simp only [near, Fin.val_last] at h
  omega

theorem XInward_last_eq_ZInward_last (L : ℕ) (hL : 0 < L) (i : Fin 2) :
    XInward L hL (lastStep L hL) i = ZInward L hL (lastStep L hL) i := by
  fin_cases i <;> simp [XInward, ZInward, lastStep]

/-- Exact common physical support of a strict X incidence edge and a strict Z
incidence edge. An old qubit contributes once, together with the named inward
corner for every original face-path incidence. No face multiplicity is XORed. -/
theorem xEdge_zEdge_common_iff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hL : 1 < L) (e : XEdge C) (d : ZEdge C)
    (t s : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hs0 : 0 < (s : ℕ)) (hsL : (s : ℕ) < L) (w : Site C L) :
    (UnitAdj C L (site C L (.xEdge e t)) w ∧
      UnitAdj C L (site C L (.zEdge d s)) w) ↔
      t = lastStep L (by omega) ∧ s = lastStep L (by omega) ∧ e.val.2 = d.val.2 ∧
      (w = site C L (.oldQ e.val.2) ∨
        ∃ p : F × Fin 2, PathMatch C e.val.1 e.val.2 d.val.1 p ∧
          w = site C L (.face p.1 (XInward L (by omega) (lastStep L (by omega)) p.2))) := by
  have hLp : 0 < L := Nat.lt_trans Nat.zero_lt_one hL
  constructor
  · rintro ⟨hxw, hzw⟩
    rcases (xEdge_unitAdj_corner_iff C L hLp e t ht0 htL w).mp hxw with hxc | hxi
    · obtain ⟨r, htr, hwr⟩ := hxc
      rcases (zEdge_unitAdj_corner_iff C L hLp d s hs0 hsL w).mp hzw with hzc | hzi
      · obtain ⟨u, hsu, hwu⟩ := hzc
        obtain ⟨hrL, huL, hqd⟩ := (xEdge_zEdge_site_eq_iff C L hLp e d r u).mp (hwr.symm.trans hwu)
        have hr : r = Fin.last L := Fin.ext hrL
        have hu : u = Fin.last L := Fin.ext huL
        subst r
        subst u
        exact ⟨near_to_last_eq_lastStep L hLp t htL htr,
          near_to_last_eq_lastStep L hLp s hsL hsu, hqd,
          Or.inl (hwr.trans (xEdge_last_site C L hLp e))⟩
      · obtain ⟨g, j, _, _, hwg⟩ := hzi
        exact False.elim ((xEdge_site_ne_interior C L e r g _
          (ZInward_strict L hL s hs0 hsL j)) (hwr.symm.trans hwg))
    · obtain ⟨f, i, hfx, hfq, hwf⟩ := hxi
      rcases (zEdge_unitAdj_corner_iff C L hLp d s hs0 hsL w).mp hzw with hzc | hzi
      · obtain ⟨u, _, hwu⟩ := hzc
        exact False.elim ((zEdge_site_ne_interior C L d u f _
          (XInward_strict L hL t ht0 htL i)) (hwu.symm.trans hwf))
      · obtain ⟨g, j, hgz, hgq, hwg⟩ := hzi
        obtain ⟨hfg, hij, ht, hs⟩ := (inward_sites_eq_iff C L hodd hL f g t s
          ht0 htL hs0 hsL i j).mp (hwf.symm.trans hwg)
        subst g
        subst j
        exact ⟨ht, hs, hfq.symm.trans hgq, Or.inr ⟨(f, i), ⟨hfx, hgz, hfq⟩,
          hwf.trans (congrArg (fun r => site C L (.face f (XInward L hLp r i))) ht)⟩⟩
  · rintro ⟨ht, hs, hqd, hw⟩
    change t = lastStep L hLp at ht
    change s = lastStep L hLp at hs
    subst t
    subst s
    rcases hw with hOld | ⟨⟨f, i⟩, ⟨hfx, hfz, hfq⟩, hwf⟩
    · refine ⟨(xEdge_unitAdj_corner_iff C L hLp e _ ht0 htL w).mpr (Or.inl ?_),
        (zEdge_unitAdj_corner_iff C L hLp d _ hs0 hsL w).mpr (Or.inl ?_)⟩
      · exact ⟨Fin.last L, near_lastStep_last L hLp,
          hOld.trans (xEdge_last_site C L hLp e).symm⟩
      · exact ⟨Fin.last L, near_lastStep_last L hLp,
          hOld.trans ((zEdge_last_site C L hLp d).trans
            (congrArg (fun q => site C L (.oldQ q)) hqd.symm)).symm⟩
    · refine ⟨(xEdge_unitAdj_corner_iff C L hLp e _ ht0 htL w).mpr
        (Or.inr ⟨f, i, hfx, hfq, hwf⟩),
        (zEdge_unitAdj_corner_iff C L hLp d _ hs0 hsL w).mpr (Or.inr ?_)⟩
      exact ⟨f, i, hfz, hfq.trans hqd,
        hwf.trans (congrArg (fun p => site C L (.face f p))
          (XInward_last_eq_ZInward_last L hLp i))⟩
/-- The inward physical data corner has mixed coordinate parity for every odd L. -/
theorem XInward_last_level_one (L : ℕ) (hodd : L % 2 = 1) (hL : 0 < L)
    (i : Fin 2) : gridLevel (XInward L hL (lastStep L hL) i).1
      (XInward L hL (lastStep L hL) i).2 = 1 := by
  have heven : (lastStep L hL : ℕ) % 2 = 0 := by
    simp only [lastStep, Fin.val_rev]
    change (L + 1 - 1 - 1) % 2 = 0
    omega
  fin_cases i <;> simp [XInward, gridLevel, heven, firstStep]

section FiniteOverlap
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- For an original-path pairing with exact coverage, the actual strict edge
row supports intersect in zero or two distinct physical data qubits. -/
theorem xEdge_zEdge_commonData_card_zero_or_two (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hL : 1 < L)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (e : XEdge C) (d : ZEdge C) (t s : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hs0 : 0 < (s : ℕ)) (hsL : (s : ℕ) < L) :
    (commonData C L (site C L (.xEdge e t)) (site C L (.zEdge d s))).card = 0 ∨
      (commonData C L (site C L (.xEdge e t)) (site C L (.zEdge d s))).card = 2 := by
  classical
  have hLp : 0 < L := Nat.lt_trans Nat.zero_lt_one hL
  by_cases hP : t = lastStep L hLp ∧ s = lastStep L hLp ∧ e.val.2 = d.val.2
  · obtain ⟨ht, hs, hqd⟩ := hP
    have hzd : C.HZ d.val.1 e.val.2 = 1 := by rw [hqd]; exact d.property
    obtain ⟨p, hp, hpu⟩ := hpaths e.val.1 e.val.2 d.val.1 e.property hzd
    let a : QSite C L := ⟨site C L (.oldQ e.val.2), rfl⟩
    let b : QSite C L := ⟨site C L (.face p.1 (XInward L hLp (lastStep L hLp) p.2)),
      (level_face_site C L hodd p.1 _).trans (XInward_last_level_one L hodd hLp p.2)⟩
    have hab : a ≠ b := by
      intro h
      have hk := (site_eq_iff_key_eq C L _ _).mp (congrArg (fun w : QSite C L => w.val) h)
      obtain ⟨hl0, hlL⟩ := lastStep_strict L hL
      have hpc := XInward_strict L hL (lastStep L hLp) hl0 hlL p.2
      change VertexKey.oldQ e.val.2 = faceKey C L p.1 _ _ at hk
      rw [strict_interior_key C L p.1 _ _ hpc.1 hpc.2.2.1 hpc.2.1 hpc.2.2.2] at hk
      cases hk
    apply commonData_card_zero_or_two_of_pair C L _ _ a b hab True
    intro w
    rw [xEdge_zEdge_common_iff C L hodd hL e d t s ht0 htL hs0 hsL w.val]
    simp only [ht, hs, eq_self, true_and]
    rw [and_iff_right hqd]
    constructor
    · rintro (hw | ⟨p', hp', hwp⟩)
      · exact Or.inl (Subtype.ext hw)
      · have hpp := hpu p' hp'
        subst p'
        exact Or.inr (Subtype.ext hwp)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp, rfl⟩
  · left
    have he : commonData C L (site C L (.xEdge e t)) (site C L (.zEdge d s)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨ht, hs, hqd, _⟩ := (xEdge_zEdge_common_iff C L hodd hL e d t s
        ht0 htL hs0 hsL w.val).mp ((mem_commonData C L _ _ w).mp hw)
      exact hP ⟨ht, hs, hqd⟩
    simp [he]

/-- The last physical row block is orthogonal for a genuinely paired original
Tanner square complex. The path uniqueness used here is proved for sorted
edgewise pairing in SubdivisionUniquePath, rather than assumed of the matrices. -/
theorem xEdge_zEdge_physical_rows_orthogonal (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (x : XSite C L) (z : ZSite C L) (e : XEdge C) (d : ZEdge C)
    (t s : Fin (L + 1)) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L)
    (hs0 : 0 < (s : ℕ)) (hsL : (s : ℕ) < L)
    (hx : x.val = site C L (.xEdge e t)) (hz : z.val = site C L (.zEdge d s)) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  classical
  change (∑ q : QSite C L, (if UnitAdj C L x.val q.val then (1 : F2) else 0) *
    (if UnitAdj C L z.val q.val then (1 : F2) else 0)) = 0
  rw [hx, hz, physical_overlap_eq_commonData_card]
  have hL : 1 < L := by omega
  rcases xEdge_zEdge_commonData_card_zero_or_two C L hodd hL hpaths e d t s ht0 htL hs0 hsL with h | h
  · simp [h]
  · simp only [h, Nat.cast_ofNat]
    decide

end FiniteOverlap
end FractionalDimension.Subdivision