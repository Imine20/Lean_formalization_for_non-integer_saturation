import FractionalDimension.SubdivisionCheckRelationSteps

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- A true physical X-check relation has one constant coefficient all along
each original X incidence chain, equal to its original X-check coefficient. -/
theorem relation_Xchain_coeff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : XSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ x : XSite C L, HXsub C L x v * a x) = 0)
    (e : XEdge C) (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) :
    a (xChainCheck C L e t hteven htL) = a ⟨site C L (.oldX e.val.1), rfl⟩ := by
  classical
  have haux : ∀ n : ℕ, ∀ s : Fin (L + 1), (s : ℕ) = n →
      ∀ (hseven : (s : ℕ) % 2 = 0) (hsL : (s : ℕ) < L),
      a (xChainCheck C L e s hseven hsL) = a ⟨site C L (.oldX e.val.1), rfl⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hsn hseven hsL
      by_cases hs0 : (s : ℕ) = 0
      · apply congrArg a
        apply Subtype.ext
        apply (site_eq_iff_key_eq C L _ _).mpr
        simp [rawKey, hs0]
      · have hs2 : 2 ≤ (s : ℕ) := by omega
        let m : Fin (L + 1) := ⟨(s : ℕ) - 1, by have := s.isLt; omega⟩
        have hm0 : 0 < (m : ℕ) := by dsimp [m]; omega
        have hmL : (m : ℕ) < L := by dsimp [m]; omega
        have hmodd : (m : ℕ) % 2 = 1 := by dsimp [m]; omega
        let p := prevDataIndex m hm0
        have hpeven : (p : ℕ) % 2 = 0 := by dsimp [p, prevDataIndex, m]; omega
        have hpL : (p : ℕ) < L := by dsimp [p, prevDataIndex, m]; omega
        have hpn : (p : ℕ) < n := by dsimp [p, prevDataIndex, m]; omega
        have hnext : nextDataIndex m hmL = s := by
          apply Fin.ext
          dsimp [nextDataIndex, m]
          omega
        have hpair := Xedge_column_sum_pair C L hodd a (xChainData C L e m hmodd)
          e m hm0 hmL hmodd rfl
        have heq := binary_eq_of_add_eq_zero _ _ (hpair.symm.trans (hrel _))
        have hright : a (xChainCheck C L e (nextDataIndex m hmL)
            (by simp only [nextDataIndex]; omega) (by simp only [nextDataIndex]; omega)) =
            a (xChainCheck C L e s hseven hsL) := by
          apply congrArg a
          apply Subtype.ext
          exact congrArg (fun r : Fin (L + 1) => site C L (.xEdge e r)) hnext
        exact hright.symm.trans (heq.symm.trans (ih (p : ℕ) hpn p rfl hpeven hpL))
  exact haux (t : ℕ) t rfl hteven htL

/-- The physical X check at an even-even named-face grid point. -/
def faceXCheck (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (f : F) (p : Grid L) (hp : gridLevel p.1 p.2 = 0) : XSite C L :=
  ⟨site C L (.face f p), (level_face_site C L hodd f p).trans hp⟩

/-- In every true check relation, all X-colored points in one named face have
the coefficient of that face's original X corner. -/
theorem relation_Xface_coeff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : XSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ x : XSite C L, HXsub C L x v * a x) = 0)
    (f : F) (p : Grid L) (hp : gridLevel p.1 p.2 = 0) :
    a (faceXCheck C L hodd f p hp) = a ⟨site C L (.oldX (C.x f)), rfl⟩ := by
  classical
  have hpos : 0 < L := by omega
  have haux : ∀ n : ℕ, ∀ q : Grid L, (q.1 : ℕ) = n →
      ∀ hq : gridLevel q.1 q.2 = 0,
      a (faceXCheck C L hodd f q hq) = a ⟨site C L (.oldX (C.x f)), rfl⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hqn hq
      obtain ⟨hqu, hqv⟩ := (gridLevel_zero_iff _ _).mp hq
      have hquL : (q.1 : ℕ) < L := by have := q.1.isLt; omega
      have hqvL : (q.2 : ℕ) < L := by have := q.2.isLt; omega
      by_cases hv0 : (q.2 : ℕ) = 0
      · let e : XEdge C := ⟨(C.x f, C.q0 f), C.xq0 f⟩
        have hshape : q = (q.1, 0) := Prod.ext rfl (Fin.ext hv0)
        have hsite : site C L (.face f q) = site C L (.xEdge e q.1) :=
          (congrArg (fun r : Grid L => site C L (.face f r)) hshape).trans
            (bottom_gluing C L hpos f q.1)
        have hcheck : faceXCheck C L hodd f q hq = xChainCheck C L e q.1 hqu hquL := Subtype.ext hsite
        exact (congrArg a hcheck).trans (relation_Xchain_coeff C L hodd a hrel e q.1 hqu hquL)
      · by_cases hu0 : (q.1 : ℕ) = 0
        · let e : XEdge C := ⟨(C.x f, C.q1 f), C.xq1 f⟩
          have hshape : q = (0, q.2) := Prod.ext (Fin.ext hu0) rfl
          have hsite : site C L (.face f q) = site C L (.xEdge e q.2) :=
            (congrArg (fun r : Grid L => site C L (.face f r)) hshape).trans
              (left_gluing C L hpos f q.2)
          have hcheck : faceXCheck C L hodd f q hq = xChainCheck C L e q.2 hqv hqvL := Subtype.ext hsite
          exact (congrArg a hcheck).trans (relation_Xchain_coeff C L hodd a hrel e q.2 hqv hqvL)
        · have hu2 : 2 ≤ (q.1 : ℕ) := by omega
          let r : Grid L := (⟨(q.1 : ℕ) - 2, by omega⟩, q.2)
          let m : Grid L := (⟨(q.1 : ℕ) - 1, by omega⟩, q.2)
          have hrlevel : gridLevel r.1 r.2 = 0 := by
            apply (gridLevel_zero_iff _ _).mpr
            dsimp [r]
            exact ⟨by omega, hqv⟩
          have hm : StrictInterior m := by
            dsimp [StrictInterior, m]
            omega
          have hmlevel : gridLevel m.1 m.2 = 1 := by
            apply (gridLevel_one_iff _ _).mpr
            dsimp [m]
            exact Or.inr ⟨by omega, hqv⟩
          let v : QSite C L := ⟨site C L (.face f m), (level_face_site C L hodd f m).trans hmlevel⟩
          let x := faceXCheck C L hodd f q hq
          let y := faceXCheck C L hodd f r hrlevel
          have hxy : x ≠ y := by
            intro h
            have hqr := face_site_injective C L f (congrArg Subtype.val h)
            have he := congrArg (fun s : Grid L => (s.1 : ℕ)) hqr
            dsimp [r] at he
            omega
          have hxv : UnitAdj C L x.val v.val := by
            refine ⟨.face f q, .face f m, rfl, rfl, rfl, Or.inl ⟨?_, rfl⟩⟩
            right
            dsimp [m]
            omega
          have hyv : UnitAdj C L y.val v.val := by
            refine ⟨.face f r, .face f m, rfl, rfl, rfl, Or.inl ⟨?_, rfl⟩⟩
            left
            dsimp [r, m]
            omega
          have heq := interior_Xcheck_coeff_eq C L hodd a hrel v f m hm rfl x y hxy hxv hyv
          have hrn : (r.1 : ℕ) < n := by dsimp [r]; omega
          exact heq.trans (ih (r.1 : ℕ) hrn r rfl hrlevel)
  exact haux (p.1 : ℕ) p rfl hp

/-- Every actual physical X-check relation is precisely the explicit F2 lift of
its coefficients on the original checks. No path or kernel-equivalence input is used. -/
theorem relation_Xcoeff_liftChecks (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : XSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ x : XSite C L, HXsub C L x v * a x) = 0) :
    a = liftChecksX C L (fun ox => a ⟨site C L (.oldX ox), rfl⟩) := by
  funext x
  rcases xSite_normal_form C L hodd x with ⟨ox, hx⟩ | ⟨e, t, ht0, htL, hteven, hx⟩ |
    ⟨f, p, _, hpu, hpv, hx⟩
  · have hx' : x = ⟨site C L (.oldX ox), rfl⟩ := Subtype.ext hx
    rw [hx', liftChecksX_oldX]
  · rw [liftChecksX_xEdge C L _ x e t ht0 htL hx]
    have hcheck : x = xChainCheck C L e t hteven htL := Subtype.ext hx
    exact (congrArg a hcheck).trans (relation_Xchain_coeff C L hodd a hrel e t hteven htL)
  · rw [liftChecksX_face C L hodd _ x f p hx]
    have hp : gridLevel p.1 p.2 = 0 := (gridLevel_zero_iff _ _).mpr ⟨hpu, hpv⟩
    have hcheck : x = faceXCheck C L hodd f p hp := Subtype.ext hx
    exact (congrArg a hcheck).trans (relation_Xface_coeff C L hodd a hrel f p hp)
end FractionalDimension.Subdivision