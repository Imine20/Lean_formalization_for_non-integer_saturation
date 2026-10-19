import FractionalDimension.SubdivisionPotentialGrid
import LLWHCloud_XEdgeCleaning

/-! Constructive physical normal forms from actual edge and face corrections. -/
namespace FractionalDimension.Subdivision
open scoped Classical
variable {X Q Z F : Type*}
section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Every physical X cycle has an explicit actual X-boundary correction to F1.
No uniform weight estimate is asserted by this algebraic normal-form theorem. -/
theorem explicit_X_normal_form (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0) :
    ∃ (u : Q → F2) (a : XSite C L → F2),
      (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) ∧
      addXCorrection C L w a = liftX C L u := by
  let w0 := XEdgeCleaning.corrected C L w
  have hw0 : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w0 v) = 0 :=
    XEdgeCleaning.corrected_preserves_cycle C L hodd horth hpaths w hw
  have hX0 : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w0 (xChainData C L e t hto) = 0 := by
    intro e t hto ht0 htL
    exact XEdgeCleaning.corrected_strict_XEdge C L hodd w _ e t ht0 htL hto rfl
  obtain ⟨u,a,hu,ha,_⟩ :=
    relative_X_canonical_form_weight_of_unique_paths C horth hpaths L hodd w0 hw0 hX0
  refine ⟨u,XEdgeCleaning.coefficient C L w + a,hu,?_⟩
  rw [addXCorrection_add]
  exact ha

/-- Actual F1 reflects the original cycle equations on old physical Z checks. -/
theorem liftX_reflects_cycles (C : TannerSquares X Q Z F) (L : ℕ) (hL : 0 < L)
    (u : Q → F2)
    (hu : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * liftX C L u v) = 0) :
    ∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0 := by
  intro z
  have h := hu ⟨site C L (.oldZ z),rfl⟩
  rw [liftX_oldZ_syndrome C L hL u z] at h
  exact h

/-- Adding one original-X gauge to the actual potential changes its seed word
by the original HX-transpose boundary, exactly through the proved F2/F1 maps. -/
theorem normal_form_add_original_Xgauge (C : TannerSquares X Q Z F)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) (u : Q → F2) (a : XSite C L → F2)
    (ha : addXCorrection C L w a = liftX C L u) (b : X → F2) :
    addXCorrection C L w (a + liftChecksX C L b) =
      liftX C L (u + (Matrix.transpose C.HX).mulVec b) := by
  rw [addXCorrection_add,ha]
  funext v
  change liftX C L u v + (∑ x : XSite C L, HXsub C L x v * liftChecksX C L b x) = _
  have h := congrFun (liftChecksX_boundary C hpaths L hodd b) v
  change (∑ x : XSite C L, HXsub C L x v * liftChecksX C L b x) = _ at h
  rw [h,map_add]
  rfl

/-- The constructive potential's internal face gradients equal the original
physical word, before any gauge shift or multiplicity estimate. -/
theorem explicit_X_potential_gradients (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (m : ℕ) (w : QSite C (2*m+1) → F2)
    (hw : ∀ z : ZSite C (2*m+1),
      (∑ v : QSite C (2*m+1), HZsub C (2*m+1) z v * w v) = 0) :
    ∃ (u : Q → F2) (a : XSite C (2*m+1) → F2),
      (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) ∧
      addXCorrection C (2*m+1) w a = liftX C (2*m+1) u ∧
      ∀ (f : F) (e : RectangleTrace.Edge m),
        RectangleTrace.gradient (faceCheckPotential C m f a) e = w (faceMixedSite C m f e) := by
  obtain ⟨u,a,hu,ha⟩ := explicit_X_normal_form C horth hpaths (2*m+1) (by omega) w hw
  refine ⟨u,a,hu,ha,?_⟩
  intro f e
  rw [faceCheckPotential_gradient]
  have h := congrFun ha (faceMixedSite C m f e)
  change w (faceMixedSite C m f e) +
    (∑ x : XSite C (2*m+1), HXsub C (2*m+1) x (faceMixedSite C m f e) * a x) = _ at h
  rw [liftX_face_below_Zsides_zero C (2*m+1) u _ f (RectangleTrace.mixed e) rfl
    (mixed_below_Zsides m e).1 (mixed_below_Zsides m e).2] at h
  exact (binary_eq_of_add_eq_zero _ _ h).symm

end Finite
end FractionalDimension.Subdivision