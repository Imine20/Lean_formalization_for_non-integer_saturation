import FractionalDimension.SubdivisionExplicitInverse
import FractionalDimension.SubdivisionConeGauge
import LLWHCloud_PhysicalGradientCount

/-! Genuine uniform controlled inverse on the unchanged connected-link physical code. -/
namespace FractionalDimension.Subdivision
open SquareGridCleaning RectangleTrace PhysicalTraceBoundary
open scoped Classical
variable {X Q Z F : Type*}

/-- Explicit uniform coefficient, independent of the odd subdivision scale. -/
def coneControl (B : ℕ) : ℕ := 1 + 16*(B+1)*B

theorem weight_mask_le {A : Type*} [Fintype A] (P : A → Prop) (w : A → F2) :
    weight (FaceWeight.mask P w) ≤ weight w := by
  have h := FaceWeight.weight_mask_partition P w
  omega

theorem liftX_zero_not_external (C : TannerSquares X Q Z F) (L : ℕ)
    (u : Q → F2) (v : QSite C L) (hv : ¬ XExternal C L v) : liftX C L u v = 0 := by
  by_contra h
  obtain ⟨q,_,hq⟩ := (liftX_nonzero_iff C L u v).mp h
  exact hv ((XExternal_iff_liftRegion C L v).mpr ⟨q,hq⟩)

theorem weight_trace_le_trace4 {m : ℕ} (h : CheckGrid m → F2) :
    weight (RectangleTrace.trace h) ≤ weight (ConeTrace.trace4 h) := by
  rw [RectangleTrace.trace, RectangleTrace.weight_sum, ConeTrace.weight_trace4]
  omega

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Every real physical X cycle has a cohomologous actual F1 representative
whose physical weight is bounded by coneControl B times its original weight.
All trace, gradient and correction estimates are proved for this same quotient. -/
theorem X_controlled_inverse (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (B : ℕ) (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (m : ℕ) (w : QSite C (2*m+1) → F2)
    (hw : ∀ z : ZSite C (2*m+1),
      (∑ v : QSite C (2*m+1), HZsub C (2*m+1) z v * w v) = 0) :
    ∃ (u : Q → F2) (a : XSite C (2*m+1) → F2),
      (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) ∧
      addXCorrection C (2*m+1) w a = liftX C (2*m+1) u ∧
      weight (liftX C (2*m+1) u) ≤ coneControl B * weight w := by
  classical
  obtain ⟨u,a,hu,ha⟩ := explicit_X_normal_form C horth hpaths (2*m+1) (by omega) w hw
  have hi : (fun v : QSite C (2*m+1) =>
      if ¬ XExternal C (2*m+1) v then boundary C m a v else 0) =
      FaceWeight.mask (fun v => ¬ XExternal C (2*m+1) v) w := by
    funext v
    by_cases hv : XExternal C (2*m+1) v
    · simp [FaceWeight.mask,hv]
    · simp only [hv,not_false_eq_true,↓reduceIte,FaceWeight.mask]
      have h := congrFun ha v
      change w v + boundary C m a v = _ at h
      rw [liftX_zero_not_external C (2*m+1) u v hv] at h
      exact (binary_eq_of_add_eq_zero _ _ h).symm
  have hgrad : (∑ f : F, weight (gradient (faceCheckPotential C m f a))) ≤ B*weight w := by
    calc
      _ = weight (fun fe : F × Edge m => gradient (faceCheckPotential C m fe.1 a) fe.2) :=
        (ConeTrace.weight_prod _).symm
      _ ≤ B * weight (fun v : QSite C (2*m+1) =>
          if ¬ XExternal C (2*m+1) v then boundary C m a v else 0) :=
        PhysicalGradientCount.gradient_weight_le_internal C m B hB a
      _ = B * weight (FaceWeight.mask (fun v => ¬ XExternal C (2*m+1) v) w) := by rw [hi]
      _ ≤ _ := Nat.mul_le_mul_left B (weight_mask_le _ _)
  obtain ⟨b,hb⟩ := exists_global_Xcone_gauge_trace C m hconn B hB a
  let ag := a + liftChecksX C (2*m+1) b
  let ug := u + (Matrix.transpose C.HX).mulVec b
  have hag : addXCorrection C (2*m+1) w ag = liftX C (2*m+1) ug :=
    normal_form_add_original_Xgauge C hpaths (2*m+1) (by omega) w u a ha b
  have hext : weight (FaceWeight.mask (XExternal C (2*m+1)) (boundary C m ag)) ≤
      16*(B+1)*(B*weight w) := by
    calc
      _ ≤ weight (fun fs : F × (Fin (m+1) ⊕ Fin (m+1)) =>
          RectangleTrace.trace (faceCheckPotential C m fs.1 ag) fs.2) :=
        external_weight_le_trace C m hcover ag
      _ = ∑ f : F, weight (RectangleTrace.trace (faceCheckPotential C m f ag)) :=
        ConeTrace.weight_prod _
      _ ≤ ∑ f : F, weight (ConeTrace.trace4 (faceCheckPotential C m f ag)) :=
        Finset.sum_le_sum (fun f _ => weight_trace_le_trace4 _)
      _ ≤ 16*(B+1)*(∑ f : F, weight (gradient (faceCheckPotential C m f a))) := hb
      _ ≤ _ := Nat.mul_le_mul_left _ hgrad
  have hcomm (x : XSite C (2*m+1)) (z : ZSite C (2*m+1)) :
      (∑ v : QSite C (2*m+1), HXsub C (2*m+1) x v * HZsub C (2*m+1) z v) = 0 := by
    have h := congrFun (congrFun
      (physical_matrices_commute_of_unique_paths C horth hpaths (2*m+1) (by omega)) x) z
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using h
  have hug : ∀ z : Z, (∑ q : Q, C.HZ z q * ug q) = 0 := by
    apply liftX_reflects_cycles C (2*m+1) (by omega) ug
    intro z
    rw [← hag]
    exact add_X_boundary_preserves_cycles C (2*m+1) hcomm w hw ag z
  refine ⟨ug,ag,hug,hag,?_⟩
  have hm : FaceWeight.mask (XExternal C (2*m+1)) (liftX C (2*m+1) ug) =
      liftX C (2*m+1) ug := by
    funext v
    by_cases hv : XExternal C (2*m+1) v
    · simp [FaceWeight.mask,hv]
    · simp [FaceWeight.mask,hv,liftX_zero_not_external C (2*m+1) ug v hv]
  have hs : FaceWeight.mask (XExternal C (2*m+1)) (liftX C (2*m+1) ug) =
      fun v => FaceWeight.mask (XExternal C (2*m+1)) w v +
        FaceWeight.mask (XExternal C (2*m+1)) (boundary C m ag) v := by
    funext v
    by_cases hv : XExternal C (2*m+1) v
    · simp only [FaceWeight.mask,hv,↓reduceIte]
      exact (congrFun hag v).symm
    · simp [FaceWeight.mask,hv]
  calc
    _ = weight (FaceWeight.mask (XExternal C (2*m+1)) (liftX C (2*m+1) ug)) := congrArg weight hm.symm
    _ = weight (fun v => FaceWeight.mask (XExternal C (2*m+1)) w v +
        FaceWeight.mask (XExternal C (2*m+1)) (boundary C m ag) v) := congrArg weight hs
    _ ≤ weight (FaceWeight.mask (XExternal C (2*m+1)) w) +
        weight (FaceWeight.mask (XExternal C (2*m+1)) (boundary C m ag)) := weight_add_le _ _
    _ ≤ weight w + 16*(B+1)*(B*weight w) := Nat.add_le_add (weight_mask_le _ _) hext
    _ = _ := by unfold coneControl; ring

/-- Uniform controlled inverse for every positive odd scale, including L=1. -/
theorem X_controlled_inverse_odd (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (B : ℕ) (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (L : ℕ) (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0) :
    ∃ (u : Q → F2) (a : XSite C L → F2),
      (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) ∧
      addXCorrection C L w a = liftX C L u ∧
      weight (liftX C L u) ≤ coneControl B * weight w := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = 2*m+1 := ⟨L/2, by omega⟩
  exact X_controlled_inverse C horth hpaths hconn hcover B hB m w hw

end Finite
end FractionalDimension.Subdivision
