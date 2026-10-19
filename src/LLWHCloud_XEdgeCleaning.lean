import FractionalDimension.SubdivisionPhysicalFaceCleaning
import FractionalDimension.SubdivisionCheckRelationSteps
import FractionalDimension.SubdivisionCommutation

/-! Explicit strict X-edge clearing on the unchanged physical quotient. -/
namespace FractionalDimension.Subdivision
namespace XEdgeCleaning
open scoped Classical
variable {X Q Z F : Type*}

/-- The physical word on an odd chain parameter, extended by zero elsewhere. -/
noncomputable def sample (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (e : XEdge C) (s : ℕ) : F2 :=
  if hs : s < L + 1 ∧ s % 2 = 1 then
    w (xChainData C L e ⟨s, hs.1⟩ hs.2) else 0

/-- Sum each odd physical datum before t exactly once. -/
noncomputable def edgePrefix (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (e : XEdge C) (t : ℕ) : F2 :=
  ∑ s ∈ Finset.range t, sample C L w e s

theorem prefix_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (e : XEdge C) : edgePrefix C L w e 0 = 0 := by
  simp [edgePrefix]

theorem prefix_pair (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (e : XEdge C) (t : Fin (L + 1))
    (ht0 : 0 < (t : ℕ)) (htodd : (t : ℕ) % 2 = 1) :
    edgePrefix C L w e ((t : ℕ) - 1) + edgePrefix C L w e ((t : ℕ) + 1) =
      w (xChainData C L e t htodd) := by
  have ht : (t : ℕ) = ((t : ℕ) - 1) + 1 := by omega
  have heven : ((t : ℕ) - 1) % 2 ≠ 1 := by omega
  have hs : sample C L w e ((t : ℕ) - 1) = 0 := by simp [sample, heven]
  have hv : sample C L w e (t : ℕ) = w (xChainData C L e t htodd) := by
    simp [sample, t.isLt, htodd]
  unfold edgePrefix
  rw [Finset.sum_range_succ, hv]
  conv_lhs => arg 2; arg 1; rw [ht, Finset.sum_range_succ, hs, add_zero]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Canonical-key matching uses one original edge ID, without face multiplicities.
Every key other than a valid strict even X-edge check receives zero. -/
noncomputable def coefficient (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (x : XSite C L) : F2 :=
  match siteKey C L x.val with
  | .xEdge ox q t =>
      if h : C.HX ox q = 1 ∧ 0 < t ∧ t < L ∧ t % 2 = 0 then
        edgePrefix C L w ⟨(ox, q), h.1⟩ t else 0
  | _ => 0

theorem coefficient_chain (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (e : XEdge C) (t : Fin (L + 1))
    (hteven : (t : ℕ) % 2 = 0) (htL : (t : ℕ) < L) :
    coefficient C L w (xChainCheck C L e t hteven htL) = edgePrefix C L w e t := by
  by_cases ht0 : (t : ℕ) = 0
  · simp [coefficient, xChainCheck, rawKey, ht0, edgePrefix]
  · simp [coefficient, xChainCheck, rawKey, ht0, ne_of_lt htL,
      e.property, show 0 < (t : ℕ) by omega, htL, hteven]

theorem coefficient_oldX (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (x : XSite C L) (ox : X)
    (hx : x.val = site C L (.oldX ox)) : coefficient C L w x = 0 := by
  simp [coefficient, hx, rawKey]

theorem coefficient_interior (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (x : XSite C L) (f : F) (p : Grid L)
    (hp : StrictInterior p) (hx : x.val = site C L (.face f p)) :
    coefficient C L w x = 0 := by
  simp [coefficient, hx, rawKey,
    strict_interior_key C L f _ _ hp.1 hp.2.2.1 hp.2.1 hp.2.2.2]

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Every strict physical X-edge datum is cleared for an arbitrary word.
No cycle, old-Q vanishing, or face incidence assumptions are used. -/
theorem clears_strict_XEdge (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (v : QSite C L)
    (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ))
    (htL : (t : ℕ) < L) (htodd : (t : ℕ) % 2 = 1)
    (hv : v.val = site C L (.xEdge e t)) :
    w v + (∑ x : XSite C L, HXsub C L x v * coefficient C L w x) = 0 := by
  rw [Xedge_column_sum_pair C L hodd _ v e t ht0 htL htodd hv,
    coefficient_chain, coefficient_chain]
  change w v + (edgePrefix C L w e ((t : ℕ) - 1) +
    edgePrefix C L w e ((t : ℕ) + 1)) = 0
  rw [prefix_pair C L w e t ht0 htodd]
  have heq : xChainData C L e t htodd = v := Subtype.ext hv.symm
  rw [heq, CharTwo.add_self_eq_zero]

/-- The correction is zero at every strict Z-edge datum: its possible X
neighbors lie strictly inside faces and have zero coefficient. -/
theorem boundary_zero_strict_ZEdge (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (v : QSite C L)
    (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ))
    (htL : (t : ℕ) < L) (hv : v.val = site C L (.zEdge e t)) :
    (∑ x : XSite C L, HXsub C L x v * coefficient C L w x) = 0 := by
  classical
  have hpos : 0 < L := by omega
  have hlarge : 1 < L := by omega
  apply Finset.sum_eq_zero
  intro x _
  by_cases ha : UnitAdj C L x.val v.val
  · have hax := unitAdj_symm C L ha
    rw [hv] at hax
    rcases (zEdge_unitAdj_iff C L hpos e t ht0 htL x.val).mp hax with
      ⟨s, _, hxs⟩ | ⟨f, _, _, hxf⟩ | ⟨f, _, _, hxf⟩
    · have hxlevel := x.property
      rw [hxs, level_site] at hxlevel
      simp only [rawKey] at hxlevel
      split_ifs at hxlevel <;> simp_all [keyLevel]
      split_ifs at hxlevel
    · have hp : StrictInterior (Fin.rev (firstStep L hpos), Fin.rev t) := by
        simp only [StrictInterior, Fin.val_rev, firstStep]
        omega
      rw [coefficient_interior C L w x f _ hp hxf, mul_zero]
    · have hp : StrictInterior (Fin.rev t, Fin.rev (firstStep L hpos)) := by
        simp only [StrictInterior, Fin.val_rev, firstStep]
        omega
      rw [coefficient_interior C L w x f _ hp hxf, mul_zero]
  · simp [HXsub, ha]

/-- The actual corrected physical word. -/
noncomputable def corrected (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (v : QSite C L) : F2 :=
  w v + ∑ x : XSite C L, HXsub C L x v * coefficient C L w x

/-- Direct evaluation of the named corrected word on any strict X edge. -/
theorem corrected_strict_XEdge (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (v : QSite C L)
    (e : XEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ))
    (htL : (t : ℕ) < L) (htodd : (t : ℕ) % 2 = 1)
    (hv : v.val = site C L (.xEdge e t)) : corrected C L w v = 0 :=
  clears_strict_XEdge C L hodd w v e t ht0 htL htodd hv

/-- The named corrected word agrees with the input on every strict Z edge. -/
theorem corrected_strict_ZEdge (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (v : QSite C L)
    (e : ZEdge C) (t : Fin (L + 1)) (ht0 : 0 < (t : ℕ))
    (htL : (t : ℕ) < L) (hv : v.val = site C L (.zEdge e t)) :
    corrected C L w v = w v := by
  unfold corrected
  rw [boundary_zero_strict_ZEdge C L hodd w v e t ht0 htL hv, add_zero]

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
/-- At unit scale no strict edge check exists and the correction is identically zero. -/
theorem coefficient_unit (C : TannerSquares X Q Z F)
    (w : QSite C 1 → F2) (x : XSite C 1) : coefficient C 1 w x = 0 := by
  unfold coefficient
  cases siteKey C 1 x.val <;> try rfl
  rename_i ox q t
  have ht : ¬ (C.HX ox q = 1 ∧ 0 < t ∧ t < 1 ∧ t % 2 = 0) := by omega
  exact dif_neg ht

/-- Cycle preservation follows from the proved global physical commutation,
with its original orthogonality and unique path coverage assumptions. -/
theorem corrected_preserves_cycle (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (z : ZSite C L) :
    (∑ v : QSite C L, HZsub C L z v * corrected C L w v) = 0 := by
  classical
  simp only [corrected, mul_add, Finset.sum_add_distrib, hw, zero_add]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  calc
    (∑ v : QSite C L, HZsub C L z v * (HXsub C L x v * coefficient C L w x)) =
        (∑ v : QSite C L, HXsub C L x v * HZsub C L z v) * coefficient C L w x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = 0 := by rw [physical_rows_orthogonal_of_unique_paths C horth hpaths L hodd, zero_mul]

end Finite
end XEdgeCleaning
end FractionalDimension.Subdivision
