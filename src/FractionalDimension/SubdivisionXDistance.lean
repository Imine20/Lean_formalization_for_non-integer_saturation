import FractionalDimension.SubdivisionControlledInverse
import FractionalDimension.SubdivisionHomology
import FractionalDimension.SubdivisionLiftWeight

/-! True pure-X distance transfer for the unchanged physical subdivision. -/
namespace FractionalDimension.Subdivision
open SquareGridCleaning
open scoped Classical
variable {X Q Z F : Type*}

theorem weight_eq_binaryWordWeight {A : Type*} [Fintype A] (w : A → F2) :
    weight w = binaryWordWeight w := rfl

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- An actual check coefficient vector always gives a full named-row boundary. -/
theorem Xcorrection_mem_rowSpan (C : TannerSquares X Q Z F) (L : ℕ)
    (a : XSite C L → F2) :
    (fun v => ∑ x : XSite C L, HXsub C L x v * a x) ∈ matrixRowSpan (HXsub C L) := by
  rw [← range_transpose_eq_matrixRowSpan]
  exact ⟨a,rfl⟩

/-- A nonboundary physical cycle cannot become a seed boundary under an actual correction. -/
theorem Xnormal_form_nonboundary (C : TannerSquares X Q Z F)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) (u : Q → F2) (a : XSite C L → F2)
    (ha : addXCorrection C L w a = liftX C L u)
    (hw : w ∉ matrixRowSpan (HXsub C L)) : u ∉ matrixRowSpan C.HX := by
  intro hu
  have hu' : u ∈ LinearMap.range (Matrix.transpose C.HX).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact hu
  have hphys : liftX C L u ∈ matrixRowSpan (HXsub C L) := by
    rw [← range_transpose_eq_matrixRowSpan]
    exact liftX_maps_boundaries C hpaths L hodd hu'
  have hsum := (matrixRowSpan (HXsub C L)).add_mem hphys (Xcorrection_mem_rowSpan C L a)
  apply hw
  convert hsum using 1
  funext v
  have h := congrFun ha v
  change w v + (∑ x : XSite C L, HXsub C L x v * a x) = liftX C L u v at h
  change w v = liftX C L u v + (∑ x : XSite C L, HXsub C L x v * a x)
  rw [← h]
  simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The genuine LLWH lower estimate in the X sector. The seed distance and
opposite incidence degree are the actual seed properties; no physical distance
or controlled inverse is assumed. The conclusion includes every odd L. -/
theorem X_distance_transfer (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (hcover : ∀ e : XEdge C, ∃ f : F,
      e.val = (C.x f,C.q0 f) ∨ e.val = (C.x f,C.q1 f))
    (B : ℕ) (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (d : ℕ)
    (hseed : ∀ u : Q → F2, (∀ z : Z, (∑ q : Q, C.HZ z q * u q) = 0) →
      u ∉ matrixRowSpan C.HX → d ≤ weight u)
    (hdegree : ∀ q : Q, 2 ≤ incidenceDegree C.HZ q)
    (L : ℕ) (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hnon : w ∉ matrixRowSpan (HXsub C L)) :
    L*d ≤ coneControl B * weight w := by
  obtain ⟨u,a,hu,ha,hwt⟩ :=
    X_controlled_inverse_odd C horth hpaths hconn hcover B hB L hodd w hw
  have hnonu := Xnormal_form_nonboundary C hpaths L hodd w u a ha hnon
  have hd := hseed u hu hnonu
  have hlift : L * weight u ≤ weight (liftX C L u) :=
    liftX_weight_lower C L hodd u (fun q _ => hdegree q)
  exact (Nat.mul_le_mul_left L hd).trans (hlift.trans hwt)

end Finite
end FractionalDimension.Subdivision
