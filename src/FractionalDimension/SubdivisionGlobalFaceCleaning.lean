import FractionalDimension.SubdivisionRelativeFaceCleaning

/-! Simultaneous explicit face-interior cleaning on the same glued physical code. -/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}
open scoped Classical
section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Each strict check belongs to just its own face; corrections are summed on
actual check IDs and their boundaries use the original deduplicated matrices. -/
noncomputable def allFaceXCorrection (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (x : XSite C L) : F2 :=
  ∑ f : F, relativeFaceXCorrection C L hodd f w x

theorem allFaceXCorrection_boundary (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (v : QSite C L) :
    (∑ x : XSite C L, HXsub C L x v * allFaceXCorrection C L hodd w x) =
      ∑ f : F, ∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x := by
  classical
  unfold allFaceXCorrection
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Other named faces cannot change a strict-interior datum. -/
theorem relativeFaceXCorrection_other_face (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (f g : F) (hfg : f ≠ g)
    (v : QSite C L) (q : Grid L) (hq : StrictInterior q)
    (hv : v.val = site C L (.face g q)) :
    (∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x) = 0 := by
  apply relativeFaceXCorrection_outside C L hodd f w v
  intro p hp
  have he := (interior_site_eq_face_iff C L g f q p hq).mp (hv.symm.trans hp.symm)
  exact hfg he.1.symm

/-- Simultaneous corrections cancel every strict face interior without requiring
any original qubit endpoint to vanish. -/
theorem allFaceXCorrection_cleans_interiors (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0)
    (v : QSite C L) (f : F) (q : Grid L) (hq : StrictInterior q)
    (hv : v.val = site C L (.face f q)) :
    w v + (∑ x : XSite C L, HXsub C L x v * allFaceXCorrection C L hodd w x) = 0 := by
  classical
  rw [allFaceXCorrection_boundary]
  rw [Finset.sum_eq_single f]
  · exact relativeFaceXCorrection_cleans_interior C L hodd f w hw hX v q hq hv
  · intro g _ hgf
    exact relativeFaceXCorrection_other_face C L hodd w g f hgf v q hq hv
  · simp

/-- One face correction vanishes at any strict X-edge datum, whether or not the
named face contains that original edge. -/
theorem relativeFaceXCorrection_Xedge_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (f : F) (e : XEdge C)
    (t : Fin (L+1)) (hto : (t : ℕ)%2=1) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
    (∑ x : XSite C L, HXsub C L x (xChainData C L e t hto) *
      relativeFaceXCorrection C L hodd f w x) = 0 := by
  classical
  by_cases hex : ∃ q : Grid L, site C L (.face f q) = (xChainData C L e t hto).val
  · obtain ⟨q,hq⟩ := hex
    apply relativeFaceXCorrection_Xside_boundary_zero C L hodd f w _ q hq.symm
    rcases (face_eq_xEdge_iff C L f q e t ht0 htL).mp hq with h | h
    · rw [h.1]; exact Or.inr rfl
    · rw [h.1]; exact Or.inl rfl
  · apply relativeFaceXCorrection_outside C L hodd f w
    exact fun q hq => hex ⟨q,hq⟩

/-- All strict X-edge data are preserved by simultaneous face cleaning. -/
theorem allFaceXCorrection_Xedge_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : QSite C L → F2) (e : XEdge C)
    (t : Fin (L+1)) (hto : (t : ℕ)%2=1) (ht0 : 0 < (t : ℕ)) (htL : (t : ℕ) < L) :
    (∑ x : XSite C L, HXsub C L x (xChainData C L e t hto) *
      allFaceXCorrection C L hodd w x) = 0 := by
  rw [allFaceXCorrection_boundary]
  apply Finset.sum_eq_zero
  exact fun f _ => relativeFaceXCorrection_Xedge_zero C L hodd w f e t hto ht0 htL

/-- A real X stabilizer boundary preserves the full physical X cycle equations. -/
theorem add_X_boundary_preserves_cycles (C : TannerSquares X Q Z F) (L : ℕ)
    (hcomm : ∀ x : XSite C L, ∀ z : ZSite C L,
      (∑ v : QSite C L, HXsub C L x v * HZsub C L z v) = 0)
    (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (c : XSite C L → F2) (z : ZSite C L) :
    (∑ v : QSite C L, HZsub C L z v *
      (w v + ∑ x : XSite C L, HXsub C L x v * c x)) = 0 := by
  classical
  calc
    _ = (∑ v : QSite C L, HZsub C L z v * w v) +
        ∑ v : QSite C L, ∑ x : XSite C L, (HZsub C L z v * HXsub C L x v) * c x := by
      simp_rw [mul_add, Finset.mul_sum, ← mul_assoc]
      exact Finset.sum_add_distrib
    _ = (∑ v : QSite C L, HZsub C L z v * w v) +
        ∑ x : XSite C L, (∑ v : QSite C L, HZsub C L z v * HXsub C L x v) * c x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = 0 := by
      rw [hw z]
      have hh (x : XSite C L) : (∑ v : QSite C L, HZsub C L z v * HXsub C L x v) = 0 := by
        simpa only [mul_comm] using hcomm x z
      simp [hh]

end Finite
end FractionalDimension.Subdivision