import FractionalDimension.SubdivisionStabilizerPairedEdges
import FractionalDimension.SubdivisionStabilizerInterior

/-!
# The actual odd-square subdivision chain identity

The explicitly defined coefficient maps satisfy F1 δ = δ F2 on the same
physical quotient as the commuting matrices. Together with LiftCycles this
constructs genuine maps on cycles and boundaries, without assuming a homology
or distance theorem.
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

/-- Exact data-site normal forms for the genuine glued quotient. -/
theorem qSite_normal_form (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (v : QSite C L) :
    (∃ q : Q, v.val = site C L (.oldQ q)) ∨
    (∃ (e : XEdge C) (t : Fin (L + 1)), 0 < (t : ℕ) ∧ (t : ℕ) < L ∧
      (t : ℕ) % 2 = 1 ∧ v.val = site C L (.xEdge e t)) ∨
    (∃ (e : ZEdge C) (t : Fin (L + 1)), 0 < (t : ℕ) ∧ (t : ℕ) < L ∧
      (t : ℕ) % 2 = 1 ∧ v.val = site C L (.zEdge e t)) ∨
    (∃ (f : F) (p : Grid L), StrictInterior p ∧ v.val = site C L (.face f p)) := by
  rcases v with ⟨v, hv⟩
  have hL : 0 < L := by omega
  cases site_normalForm C L hL v with
  | oldX x => simp [level_site, rawKey, keyLevel] at hv
  | oldQ q => exact Or.inl ⟨q, rfl⟩
  | oldZ z => simp [level_site, rawKey, keyLevel] at hv
  | xEdge e t ht0 htL =>
    refine Or.inr (Or.inl ⟨e, t, ht0, htL, ?_, rfl⟩)
    simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hv
    split_ifs at hv with ht
    omega
  | zEdge e t ht0 htL =>
    refine Or.inr (Or.inr (Or.inl ⟨e, t, ht0, htL, ?_, rfl⟩))
    simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hv
    split_ifs at hv with ht <;> omega
  | interior f p hp => exact Or.inr (Or.inr (Or.inr ⟨f, p, hp, rfl⟩))

section FiniteChainMap
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The actual X-sector outer chain identity for every odd subdivision scale. -/
theorem liftChecksX_boundary (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (c : X → F2) :
    (HXsub C L).transpose.mulVec (liftChecksX C L c) =
      liftX C L ((Matrix.transpose C.HX).mulVec c) := by
  funext v
  change (∑ x : XSite C L, HXsub C L x v * liftChecksX C L c x) = _
  rcases qSite_normal_form C L hodd v with ⟨q, hv⟩ | ⟨e, t, ht0, htL, htodd, hv⟩ |
    ⟨d, t, ht0, htL, htodd, hv⟩ | ⟨f, p, hp, hv⟩
  · have hv' : v = ⟨site C L (.oldQ q), rfl⟩ := Subtype.ext hv
    rw [hv', liftX_oldQ]
    exact liftChecksX_oldQ_row C L hodd c q
  · rw [liftChecksX_Xedge_row_zero C L hodd c v e t ht0 htL htodd hv]
    symm
    change liftXValue C L ((Matrix.transpose C.HX).mulVec c) v = 0
    simp [liftXValue, hv, rawKey, ne_of_gt ht0, ne_of_lt htL]
  · calc
      _ = ∑ x : X, C.HX x d.val.2 * c x :=
        liftChecksX_Zedge_row C hpaths L hodd c v d t ht0 htL htodd hv
      _ = liftX C L ((Matrix.transpose C.HX).mulVec c) v := by
        have hv' : v = zChainData C L d t htodd := Subtype.ext hv
        rw [hv', liftX_zChainData]
        rfl
  · rw [interior_liftChecksX_sum_zero C L hodd c v f p hp hv]
    exact (liftX_strict_face_zero C L ((Matrix.transpose C.HX).mulVec c) f p hp v hv).symm

/-- The actual dual Z-sector outer chain identity. -/
theorem liftChecksZ_boundary (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (c : Z → F2) :
    (HZsub C L).transpose.mulVec (liftChecksZ C L c) =
      liftZ C L ((Matrix.transpose C.HZ).mulVec c) := by
  funext v
  change (∑ z : ZSite C L, HZsub C L z v * liftChecksZ C L c z) = _
  rcases qSite_normal_form C L hodd v with ⟨q, hv⟩ | ⟨e, t, ht0, htL, htodd, hv⟩ |
    ⟨d, t, ht0, htL, htodd, hv⟩ | ⟨f, p, hp, hv⟩
  · have hv' : v = ⟨site C L (.oldQ q), rfl⟩ := Subtype.ext hv
    rw [hv', liftZ_oldQ]
    exact liftChecksZ_oldQ_row C L hodd c q
  · calc
      _ = ∑ z : Z, C.HZ z e.val.2 * c z :=
        liftChecksZ_Xedge_row C hpaths L hodd c v e t ht0 htL htodd hv
      _ = liftZ C L ((Matrix.transpose C.HZ).mulVec c) v := by
        have hv' : v = xChainData C L e t htodd := Subtype.ext hv
        rw [hv', liftZ_xChainData]
        rfl
  · rw [liftChecksZ_Zedge_row_zero C L hodd c v d t ht0 htL htodd hv]
    symm
    change liftZValue C L ((Matrix.transpose C.HZ).mulVec c) v = 0
    simp [liftZValue, hv, rawKey, ne_of_gt ht0, ne_of_lt htL]
  · rw [interior_liftChecksZ_sum_zero C L hodd c v f p hp hv]
    exact (liftZ_strict_face_zero C L ((Matrix.transpose C.HZ).mulVec c) f p hp v hv).symm

/-- Original full X-row boundaries map into the actual physical X-row boundaries. -/
theorem liftX_maps_boundaries (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.range (Matrix.transpose C.HX).mulVecLin ≤
      (LinearMap.range (HXsub C L).transpose.mulVecLin).comap (liftX C L) := by
  rintro w ⟨c, rfl⟩
  exact ⟨liftChecksX C L c, liftChecksX_boundary C hpaths L hodd c⟩

/-- Dual original full Z-row boundaries also map into physical boundaries. -/
theorem liftZ_maps_boundaries (C : TannerSquares X Q Z F)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) :
    LinearMap.range (Matrix.transpose C.HZ).mulVecLin ≤
      (LinearMap.range (HZsub C L).transpose.mulVecLin).comap (liftZ C L) := by
  rintro w ⟨c, rfl⟩
  exact ⟨liftChecksZ C L c, liftChecksZ_boundary C hpaths L hodd c⟩

end FiniteChainMap
end FractionalDimension.Subdivision