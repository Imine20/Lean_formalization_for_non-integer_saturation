import FractionalDimension.SubdivisionFaceCleaningWeight
import FractionalDimension.SubdivisionBoundaryNormalForm

/-! An actual weight-controlled relative canonical form on the glued physical code. -/
namespace FractionalDimension.Subdivision
open scoped Classical
variable {X Q Z F : Type*}
section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

noncomputable def addXCorrection (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (a : XSite C L → F2) (v : QSite C L) : F2 :=
  w v + ∑ x : XSite C L, HXsub C L x v * a x

@[simp] theorem addXCorrection_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) : addXCorrection C L w 0 = w := by
  funext v
  simp [addXCorrection]

theorem addXCorrection_add (C : TannerSquares X Q Z F) (L : ℕ)
    (w : QSite C L → F2) (a b : XSite C L → F2) :
    addXCorrection C L w (a+b) = addXCorrection C L (addXCorrection C L w a) b := by
  funext v
  simp only [addXCorrection, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]

/-- Clean any finite set of named faces by actual stabilizer corrections, never
increasing total physical weight and never changing the already-empty X edges. -/
theorem clean_finite_faces_weight (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1)
    (hcomm : ∀ x : XSite C L, ∀ z : ZSite C L,
      (∑ v : QSite C L, HXsub C L x v * HZsub C L z v) = 0)
    (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0)
    (s : Finset F) :
    ∃ a : XSite C L → F2,
      SquareGridCleaning.weight (addXCorrection C L w a) ≤ SquareGridCleaning.weight w ∧
      (∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * addXCorrection C L w a v) = 0) ∧
      (∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
        0 < (t : ℕ) → (t : ℕ) < L → addXCorrection C L w a (xChainData C L e t hto) = 0) ∧
      (∀ f ∈ s, ∀ q : Grid L, StrictInterior q →
        ∀ v : QSite C L, v.val = site C L (.face f q) → addXCorrection C L w a v = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp only [addXCorrection_zero]
    exact ⟨le_rfl, hw, hX, by simp⟩
  | @insert f s hfs ih =>
    obtain ⟨a, haweight, hacycle, haX, haface⟩ := ih
    let va := addXCorrection C L w a
    let b := relativeFaceXCorrection C L hodd f va
    refine ⟨a+b, ?_⟩
    rw [addXCorrection_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (relativeFaceXCorrection_weight_nonincrease C L hodd f va hacycle haX).trans haweight
    · exact add_X_boundary_preserves_cycles C L hcomm va hacycle b
    · intro e t hto ht0 htL
      change va (xChainData C L e t hto) +
        (∑ x : XSite C L, HXsub C L x (xChainData C L e t hto) *
          relativeFaceXCorrection C L hodd f va x) = 0
      rw [relativeFaceXCorrection_Xedge_zero C L hodd va f e t hto ht0 htL,
        add_zero]
      exact haX e t hto ht0 htL
    · intro g hg q hq v hv
      simp only [Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · exact relativeFaceXCorrection_cleans_interior C L hodd g va hacycle haX v q hq hv
      · have hfg : f ≠ g := by intro he; subst g; exact hfs hg
        change va v + (∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f va x) = 0
        rw [relativeFaceXCorrection_other_face C L hodd va f g hfg v q hq hv, add_zero]
        exact haface g hg q hq v hv

/-- Genuine relative controlled inverse: every physical X cycle already empty on
strict X edges has a cohomologous actual F1 representative of no larger weight.
This is not the unrestricted LLWH distance theorem. -/
theorem relative_X_canonical_form_weight (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1)
    (hcomm : ∀ x : XSite C L, ∀ z : ZSite C L,
      (∑ v : QSite C L, HXsub C L x v * HZsub C L z v) = 0)
    (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0) :
    ∃ (u : Q → F2) (a : XSite C L → F2),
      (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) ∧
      addXCorrection C L w a = liftX C L u ∧
      SquareGridCleaning.weight (liftX C L u) ≤ SquareGridCleaning.weight w := by
  obtain ⟨a, haweight, hacycle, haX, haface⟩ :=
    clean_finite_faces_weight C L hodd hcomm w hw hX Finset.univ
  let va := addXCorrection C L w a
  have he : ∀ (e : XEdge C) (t : Fin (L+1)), 0 < (t : ℕ) → (t : ℕ) < L →
      ∀ hto : (t : ℕ)%2=1, va (xChainData C L e t hto) = 0 := by
    intro e t ht0 htL hto
    exact haX e t hto ht0 htL
  have hf : ∀ (f : F) (q : Grid L), StrictInterior q →
      ∀ v : QSite C L, v.val = site C L (.face f q) → va v = 0 := by
    intro f q hq v hv
    exact haface f (Finset.mem_univ f) q hq v hv
  let u : Q → F2 := fun q => va ⟨site C L (.oldQ q), rfl⟩
  have hnorm : va = liftX C L u := boundary_Xcycle_normal_form C L hodd va hacycle he hf
  refine ⟨u, a, boundary_Xcycle_seed_cycle C L hodd va hacycle he hf, hnorm, ?_⟩
  rw [← hnorm]
  exact haweight


/-- The relative controlled inverse uses the already-proved physical commutation
of the original square realization; commutation is not a new certificate input. -/
theorem relative_X_canonical_form_weight_of_unique_paths (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0) :
    ∃ (u : Q → F2) (a : XSite C L → F2),
      (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) ∧
      addXCorrection C L w a = liftX C L u ∧
      SquareGridCleaning.weight (liftX C L u) ≤ SquareGridCleaning.weight w := by
  apply relative_X_canonical_form_weight C L hodd _ w hw hX
  intro x z
  have h := congrFun (congrFun
    (physical_matrices_commute_of_unique_paths C horth hpaths L hodd) x) z
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using h
end Finite
end FractionalDimension.Subdivision