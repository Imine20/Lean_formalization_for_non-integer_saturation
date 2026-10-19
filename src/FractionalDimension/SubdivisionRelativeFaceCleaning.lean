import FractionalDimension.SubdivisionPhysicalFaceCleaning
import SubdivisionWindowCleaning

/-! Relative physical face cleaning with arbitrary old-qubit endpoint values. -/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}
open scoped Classical

/-- A strict Z check can only have an X-side boundary neighbor, never an old-Q
endpoint or an odd-L Z-side neighbor. -/
theorem Zinterior_boundary_neighbor {L : ℕ} (hodd : L % 2 = 1)
    (r q : Grid L) (hr : StrictInterior r) (hz : gridLevel r.1 r.2 = 2)
    (ha : gridAdj r q) (hq : ¬ StrictInterior q) :
    ((q.1 : ℕ) = 0 ∨ (q.2 : ℕ) = 0) ∧ (q.1 : ℕ) < L ∧ (q.2 : ℕ) < L := by
  have hp := (gridLevel_two_iff _ _).mp hz
  have hb := q.1.isLt
  have hb' := q.2.isLt
  simp only [gridAdj, near, Fin.ext_iff] at ha
  unfold StrictInterior at hr hq
  omega

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
/-- Zero on strict actual X-edge data implies zero on either grid X side away
from its old-Q endpoint. -/
theorem faceQRestriction_Xside_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0)
    (q : Grid L) (hd : gridLevel q.1 q.2 = 1)
    (hb : (q.1 : ℕ) = 0 ∨ (q.2 : ℕ) = 0)
    (huL : (q.1 : ℕ) < L) (hvL : (q.2 : ℕ) < L) :
    faceQRestriction C L hodd f w q = 0 := by
  have hL : 0 < L := by omega
  have hp := (gridLevel_one_iff _ _).mp hd
  rcases hb with hu0 | hv0
  · have hto : (q.2 : ℕ)%2=1 := by omega
    let e : XEdge C := ⟨(C.x f, C.q1 f), C.xq1 f⟩
    have he : site C L (.face f q) = site C L (.xEdge e q.2) := by
      have hq : q = (0, q.2) := Prod.ext (Fin.ext hu0) rfl
      rw [hq]
      exact left_gluing C L hL f q.2
    rw [faceQRestriction_eq C L hodd f w (xChainData C L e q.2 hto) q he.symm]
    exact hX e q.2 hto (by omega) hvL
  · have hto : (q.1 : ℕ)%2=1 := by omega
    let e : XEdge C := ⟨(C.x f, C.q0 f), C.xq0 f⟩
    have he : site C L (.face f q) = site C L (.xEdge e q.1) := by
      have hq : q = (q.1, 0) := Prod.ext rfl (Fin.ext hv0)
      rw [hq]
      exact bottom_gluing C L hL f q.1
    rw [faceQRestriction_eq C L hodd f w (xChainData C L e q.1 hto) q he.symm]
    exact hX e q.1 hto (by omega) huL

/-- Only strict interior data are supplied to the grid correction. -/
noncomputable def faceInteriorWord (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2) : Grid L → F2 :=
  SquareGridCleaning.interiorWord (faceQRestriction C L hodd f w)

/-- Empty strict X edges and the actual physical cycle equations imply local
admissibility without assuming any old-Q endpoint is zero. -/
theorem faceInteriorWord_admissible (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0) :
    SquareGridCleaning.Admissible (faceInteriorWord C L hodd f w) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro q hd
    simp [faceInteriorWord, SquareGridCleaning.interiorWord, faceQRestriction, hd]
  · intro q hb
    have hn : ¬ StrictInterior q := by unfold StrictInterior; omega
    simp [faceInteriorWord, SquareGridCleaning.interiorWord, hn]
  · intro r hr hz
    calc
      _ = ∑ q : Grid L, if gridAdj r q then faceQRestriction C L hodd f w q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases ha : gridAdj r q
        · simp only [ha, ↓reduceIte]
          by_cases hq : StrictInterior q
          · simp [faceInteriorWord, SquareGridCleaning.interiorWord, hq]
          · have hb := Zinterior_boundary_neighbor hodd r q hr hz ha hq
            have hd := gridAdj_two_level_one r q hz ha
            have hwq := faceQRestriction_Xside_zero C L hodd f w hX q hd hb.1 hb.2.1 hb.2.2
            simp [faceInteriorWord, SquareGridCleaning.interiorWord, hq, hwq]
        · simp [ha]
      _ = 0 := by rw [faceQRestriction_Z_syndrome C L hodd f w r hr hz]; exact hw _

/-- The actual physical coefficient vector for this endpoint-independent cleaning. -/
noncomputable def relativeFaceXCorrection (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2) : XSite C L → F2 :=
  faceXPrefixCorrection C L hodd f (faceInteriorWord C L hodd f w)

/-- The actual stabilizer boundary cancels every strict interior physical datum. -/
theorem relativeFaceXCorrection_cleans_interior (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0)
    (v : QSite C L) (q : Grid L) (hq : StrictInterior q)
    (hv : v.val = site C L (.face f q)) :
    w v + (∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x) = 0 := by
  unfold relativeFaceXCorrection
  rw [faceXPrefixCorrection_boundary_on_face C L hodd f _ v q hv]
  have he := SquareGridCleaning.strict_interior_cleaned hodd _
    (faceInteriorWord_admissible C L hodd f w hw hX) q hq
  simpa only [faceInteriorWord, SquareGridCleaning.interiorWord, hq, ↓reduceIte,
    faceQRestriction_eq C L hodd f w v q hv] using he

/-- Strict-face corrections preserve all X-side data, including old-Q endpoints. -/
theorem relativeFaceXCorrection_Xside_boundary_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (v : QSite C L) (q : Grid L) (hv : v.val = site C L (.face f q))
    (hq : (q.1 : ℕ) = 0 ∨ (q.2 : ℕ) = 0) :
    (∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x) = 0 := by
  unfold relativeFaceXCorrection
  rw [faceXPrefixCorrection_boundary_on_face C L hodd f _ v q hv]
  exact SquareGridCleaning.delta_correction_X_boundary _ q hq

/-- No qubit outside the named physical face is changed. -/
theorem relativeFaceXCorrection_outside (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2) (v : QSite C L)
    (hv : ∀ q : Grid L, site C L (.face f q) ≠ v.val) :
    (∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x) = 0 :=
  faceXCheckExtension_boundary_outside C L hodd f _ v hv

end Finite
end FractionalDimension.Subdivision