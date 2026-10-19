import FractionalDimension.SubdivisionCheckRelationSteps

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- A true physical X-check relation has one constant coefficient all along
each original Z incidence chain, equal to its original Z-check coefficient. -/
theorem relation_Zchain_coeff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : ZSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ x : ZSite C L, HZsub C L x v * a x) = 0)
    (e : ZEdge C) (t : Fin (L + 1)) (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) :
    a (zChainCheck C L e t hteven htL) = a ⟨site C L (.oldZ e.val.1), rfl⟩ := by
  classical
  have haux : ∀ n : ℕ, ∀ s : Fin (L + 1), (s : ℕ) = n →
      ∀ (hseven : (s : ℕ) % 2 = 0) (hsL : (s : ℕ) < L),
      a (zChainCheck C L e s hseven hsL) = a ⟨site C L (.oldZ e.val.1), rfl⟩ := by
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
        have hpair := Zedge_column_sum_pair C L hodd a (zChainData C L e m hmodd)
          e m hm0 hmL hmodd rfl
        have heq := binary_eq_of_add_eq_zero _ _ (hpair.symm.trans (hrel _))
        have hright : a (zChainCheck C L e (nextDataIndex m hmL)
            (by simp only [nextDataIndex]; omega) (by simp only [nextDataIndex]; omega)) =
            a (zChainCheck C L e s hseven hsL) := by
          apply congrArg a
          apply Subtype.ext
          exact congrArg (fun r : Fin (L + 1) => site C L (.zEdge e r)) hnext
        exact hright.symm.trans (heq.symm.trans (ih (p : ℕ) hpn p rfl hpeven hpL))
  exact haux (t : ℕ) t rfl hteven htL


/-- A physical Z-colored grid point, including the two glued Z boundaries. -/
def faceZCheck (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (f : F) (u v : Fin (L + 1)) (hu : (u : ℕ) % 2 = 1) (hv : (v : ℕ) % 2 = 1) :
    ZSite C L :=
  ⟨site C L (.face f (u, v)), by
    rw [level_face_site C L hodd]
    simp [gridLevel, hu, hv]⟩

/-- Every Z-grid relation coefficient is forced to the actual old Z corner.
The proof propagates across strict interior data columns toward the Z boundary. -/
theorem relation_Zface_coeff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : ZSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ z : ZSite C L, HZsub C L z v * a z) = 0)
    (f : F) (u v : Fin (L + 1)) (hu : (u : ℕ) % 2 = 1) (hv : (v : ℕ) % 2 = 1) :
    a (faceZCheck C L hodd f u v hu hv) = a ⟨site C L (.oldZ (C.z f)), rfl⟩ := by
  classical
  have hL : 0 < L := by omega
  have hv0 : 0 < (v : ℕ) := by omega
  have hvle : (v : ℕ) ≤ L := Nat.le_of_lt_succ v.isLt
  have haux : ∀ n : ℕ, ∀ s : Fin (L + 1), L - (s : ℕ) = n →
      ∀ hs : (s : ℕ) % 2 = 1,
      a (faceZCheck C L hodd f s v hs hv) = a ⟨site C L (.oldZ (C.z f)), rfl⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hsn hs
      have hsle : (s : ℕ) ≤ L := Nat.le_of_lt_succ s.isLt
      have hs0 : 0 < (s : ℕ) := by omega
      by_cases hsL : (s : ℕ) = L
      · have he : s = Fin.last L := Fin.ext hsL
        have heven : (Fin.rev v : ℕ) % 2 = 0 := by simp only [Fin.val_rev]; omega
        have hlt : (Fin.rev v : ℕ) < L := by simp only [Fin.val_rev]; omega
        have heq : faceZCheck C L hodd f s v hs hv =
            zChainCheck C L ⟨(C.z f, C.q0 f), C.zq0 f⟩ (Fin.rev v) heven hlt := by
          apply Subtype.ext
          change site C L (.face f (s, v)) = _
          rw [he]
          exact right_gluing C L hL f v
        rw [heq]
        exact relation_Zchain_coeff C L hodd a hrel _ _ heven hlt
      · by_cases hvL : (v : ℕ) = L
        · have he : v = Fin.last L := Fin.ext hvL
          have heven : (Fin.rev s : ℕ) % 2 = 0 := by simp only [Fin.val_rev]; omega
          have hlt : (Fin.rev s : ℕ) < L := by simp only [Fin.val_rev]; omega
          have heq : faceZCheck C L hodd f s v hs hv =
              zChainCheck C L ⟨(C.z f, C.q1 f), C.zq1 f⟩ (Fin.rev s) heven hlt := by
            apply Subtype.ext
            change site C L (.face f (s, v)) = _
            rw [he]
            exact top_gluing C L hL f s
          rw [heq]
          exact relation_Zchain_coeff C L hodd a hrel _ _ heven hlt
        · have hs2 : (s : ℕ) + 2 ≤ L := by omega
          let mid : Fin (L + 1) := ⟨(s : ℕ) + 1, by omega⟩
          let nxt : Fin (L + 1) := ⟨(s : ℕ) + 2, by omega⟩
          have hnodd : (nxt : ℕ) % 2 = 1 := by dsimp [nxt]; omega
          let d : QSite C L := ⟨site C L (.face f (mid, v)), by
            rw [level_face_site C L hodd]
            have hm : (mid : ℕ) % 2 = 0 := by dsimp [mid]; omega
            simp [gridLevel, hm, hv]⟩
          have hp : StrictInterior (mid, v) := by
            dsimp [StrictInterior, mid]
            omega
          have hne : faceZCheck C L hodd f s v hs hv ≠
              faceZCheck C L hodd f nxt v hnodd hv := by
            intro heq
            have hpq := face_site_injective C L f (congrArg Subtype.val heq)
            have he := congrArg (fun p : Grid L => (p.1 : ℕ)) hpq
            dsimp [nxt] at he
            omega
          have hadj : UnitAdj C L (faceZCheck C L hodd f s v hs hv).val d.val := by
            refine ⟨.face f (s, v), .face f (mid, v), rfl, rfl, rfl, ?_⟩
            left
            constructor
            · left; rfl
            · rfl
          have hnadj : UnitAdj C L (faceZCheck C L hodd f nxt v hnodd hv).val d.val := by
            refine ⟨.face f (nxt, v), .face f (mid, v), rfl, rfl, rfl, ?_⟩
            left
            constructor
            · right; rfl
            · rfl
          have heq := interior_Zcheck_coeff_eq C L hodd a hrel d f (mid, v) hp rfl
            (faceZCheck C L hodd f s v hs hv) (faceZCheck C L hodd f nxt v hnodd hv)
            hne hadj hnadj
          have hn : L - (nxt : ℕ) < n := by dsimp [nxt]; omega
          exact heq.trans (ih (L - (nxt : ℕ)) hn nxt rfl hnodd)
  exact haux (L - (u : ℕ)) u rfl hu

/-- The full physical Z-check relation has no extra coefficients: it is exactly
F2 applied to its restriction to the original Z checks. -/
theorem relation_Zcheck_coeff (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : ZSite C L → F2)
    (hrel : ∀ v : QSite C L, (∑ z : ZSite C L, HZsub C L z v * a z) = 0) :
    a = liftChecksZ C L (fun oz => a ⟨site C L (.oldZ oz), rfl⟩) := by
  funext z
  rcases zSite_normal_form C L hodd z with ⟨oz, hz⟩ |
    ⟨e, t, ht0, htL, hteven, hz⟩ | ⟨f, p, hp, hu, hv, hz⟩
  · have heq : z = ⟨site C L (.oldZ oz), rfl⟩ := Subtype.ext hz
    rw [heq]
    rfl
  · have heq : z = zChainCheck C L e t hteven htL := Subtype.ext hz
    rw [heq, liftChecksZ_zChainCheck]
    exact relation_Zchain_coeff C L hodd a hrel e t hteven htL
  · have heq : z = faceZCheck C L hodd f p.1 p.2 hu hv := Subtype.ext hz
    rw [liftChecksZ_face C L hodd _ z f p hz, heq]
    exact relation_Zface_coeff C L hodd a hrel f p.1 p.2 hu hv

end FractionalDimension.Subdivision
