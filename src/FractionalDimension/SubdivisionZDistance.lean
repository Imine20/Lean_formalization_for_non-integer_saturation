import FractionalDimension.SubdivisionXDistance
import FractionalDimension.SubdivisionDualTransport

/-! Quantitative Z-sector transfer through the true physical quotient duality. -/
namespace FractionalDimension.Subdivision
open SquareGridCleaning
open scoped Classical
variable {X Q Z F : Type*}

theorem qCorner_dualSquares (C : TannerSquares X Q Z F) (f : F) (i : Fin 2) :
    qCorner (dualSquares C) f i = qCorner C f i.rev := by
  fin_cases i <;> rfl

theorem PathMatch_dualSquares_iff (C : TannerSquares X Q Z F)
    (z : Z) (q : Q) (x : X) (p : F × Fin 2) :
    PathMatch (dualSquares C) z q x p ↔ PathMatch C x q z (p.1,p.2.rev) := by
  simp only [PathMatch,qCorner_dualSquares]
  change (C.z p.1 = z ∧ C.x p.1 = x ∧ qCorner C p.1 p.2.rev = q) ↔ _
  tauto

theorem unique_paths_dualSquares (C : TannerSquares X Q Z F)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p) :
    ∀ z q x, (dualSquares C).HX z q = 1 → (dualSquares C).HZ x q = 1 →
      ∃! p : F × Fin 2, PathMatch (dualSquares C) z q x p := by
  intro z q x hz hx
  obtain ⟨p,hp,huniq⟩ := hpaths x q z hx hz
  refine ⟨(p.1,p.2.rev),?_,?_⟩
  · apply (PathMatch_dualSquares_iff C z q x _).mpr
    simpa only [Fin.rev_rev] using hp
  · intro p' hp'
    have he := huniq (p'.1,p'.2.rev) ((PathMatch_dualSquares_iff C z q x p').mp hp')
    have he' := congrArg (fun a : F × Fin 2 => (a.1,a.2.rev)) he
    simpa only [Fin.rev_rev,Prod.eta] using he'

theorem xLinkGraph_dualSquares (C : TannerSquares X Q Z F) (z : Z) :
    xLinkGraph (dualSquares C) z = zLinkGraph C z := by
  ext a b
  change (∃ f, C.z f = z ∧ (C.q1 f = a.val ∧ C.q0 f = b.val ∨
      C.q0 f = a.val ∧ C.q1 f = b.val)) ↔
    (∃ f, C.z f = z ∧ (C.q0 f = a.val ∧ C.q1 f = b.val ∨
      C.q1 f = a.val ∧ C.q0 f = b.val))
  constructor <;> rintro ⟨f,hf,h⟩ <;> exact ⟨f,hf,h.symm⟩

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
/-- Nontrivial physical Z classes stay nontrivial under the genuine quotient duality. -/
theorem dualWord_Znonboundary (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : QSite C L → F2) (hw : w ∉ matrixRowSpan (HZsub C L)) :
    dualWord C L hodd w ∉ matrixRowSpan (HXsub (dualSquares C) L) := by
  intro hd
  change dualWord C L hodd w ∈ Submodule.span F2 (Set.range (HXsub (dualSquares C) L)) at hd
  rw [← dual_HZ_rowSpan C L hodd] at hd
  obtain ⟨v,hv,he⟩ := hd
  have he' : v = w := (dualWordLinearEquiv C L hodd).injective he
  exact hw (he' ▸ hv)

/-- Full lower transfer for every actual physical Z-cycle and every odd L.
The proof reindexes the same physical quotient, including its named-row spans. -/
theorem Z_distance_transfer (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (hconn : ∀ z : Z, (zLinkGraph C z).Preconnected)
    (hcover : ∀ e : ZEdge C, ∃ f : F,
      e.val = (C.z f,C.q0 f) ∨ e.val = (C.z f,C.q1 f))
    (B : ℕ) (hB : ∀ z : Z, Fintype.card {f : F // C.z f = z} ≤ B)
    (d : ℕ)
    (hseed : ∀ u : Q → F2, (∀ x : X, (∑ q : Q, C.HX x q * u q) = 0) →
      u ∉ matrixRowSpan C.HZ → d ≤ weight u)
    (hdegree : ∀ q : Q, 2 ≤ incidenceDegree C.HX q)
    (L : ℕ) (hodd : L % 2 = 1) (w : QSite C L → F2)
    (hw : ∀ x : XSite C L, (∑ v : QSite C L, HXsub C L x v * w v) = 0)
    (hnon : w ∉ matrixRowSpan (HZsub C L)) :
    L*d ≤ coneControl B * weight w := by
  have horth' : ∀ z x, (∑ q : Q, (dualSquares C).HX z q * (dualSquares C).HZ x q) = 0 := by
    intro z x
    simpa only [dualSquares,mul_comm] using horth x z
  have hconn' : ∀ z : Z, (xLinkGraph (dualSquares C) z).Preconnected := by
    intro z
    rw [xLinkGraph_dualSquares]
    exact hconn z
  have hcover' : ∀ e : XEdge (dualSquares C), ∃ f : F,
      e.val = ((dualSquares C).x f,(dualSquares C).q0 f) ∨
      e.val = ((dualSquares C).x f,(dualSquares C).q1 f) := by
    intro e
    obtain ⟨f,hf⟩ := hcover e
    exact ⟨f,hf.symm⟩
  have hw' : ∀ z : ZSite (dualSquares C) L,
      (∑ v : QSite (dualSquares C) L, HZsub (dualSquares C) L z v * dualWord C L hodd w v) = 0 := by
    intro z
    obtain ⟨x,rfl⟩ := (xSiteDualEquiv C L hodd).surjective z
    exact (dual_HZ_mulVec C L hodd w x).trans (hw x)
  have h := X_distance_transfer (dualSquares C) horth'
    (unique_paths_dualSquares C hpaths) hconn' hcover' B hB d hseed hdegree L hodd
      (dualWord C L hodd w) hw' (dualWord_Znonboundary C L hodd w hnon)
  simpa only [weight_eq_binaryWordWeight,dualWord_weight] using h

end Finite
end FractionalDimension.Subdivision
