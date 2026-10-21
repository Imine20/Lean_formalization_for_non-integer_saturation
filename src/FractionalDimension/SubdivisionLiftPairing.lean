import FractionalDimension.SubdivisionLiftCycles
import FractionalDimension.SubdivisionQubitCount
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Exact pairing preservation and nontrivial-cycle preservation

The middle maps intersect only at original qubits. Hence they preserve the
binary seed pairing exactly. Together with dual cycle preservation and the
finite nondegenerate dot pairing, this reflects physical row-space membership
back to original row-space membership. No homology equivalence is assumed.
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

section FinitePairing
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The actual X/Z middle maps preserve the seed's ordinary binary pairing. -/
theorem lift_pairing_eq (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (u v : Q → F2) :
    (∑ a : QSite C L, liftX C L u a * liftZ C L v a) = ∑ q : Q, u q * v q := by
  classical
  have hx (e : XEdge C) (t : CountCoord L 1) :
      liftX C L u (qCountSite C L hodd (.inr (.inl (e, t)))) = 0 := by
    change liftXValue C L u _ = _
    simp only [liftXValue, qCountSite, qCountRaw, siteKey_site, rawKey_xCount]
  have hz (e : ZEdge C) (t : CountCoord L 1) :
      liftZ C L v (qCountSite C L hodd (.inr (.inr (.inl (e, t))))) = 0 := by
    change liftZValue C L v _ = _
    simp only [liftZValue, qCountSite, qCountRaw, siteKey_site, rawKey_zCount]
  have hi (f : F) (p : CountInterior L) :
      liftX C L u (qCountSite C L hodd (.inr (.inr (.inr (f, p))))) = 0 := by
    change liftXValue C L u _ = _
    simp only [liftXValue, qCountSite, qCountRaw, siteKey_site, rawKey_interiorCount]
  rw [← (qCountEquiv C L hodd).sum_comp
    (fun a : QSite C L => liftX C L u a * liftZ C L v a)]
  change (∑ a : QCountForm C L, liftX C L u (qCountSite C L hodd a) *
    liftZ C L v (qCountSite C L hodd a)) = _
  simp only [QCountForm, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hx, hz, hi, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

end FinitePairing

/-- Generic ordinary dot bilinear form on finite binary words. -/
def finiteDotForm {A : Type*} [Fintype A] : LinearMap.BilinForm F2 (A → F2) :=
  LinearMap.mk₂ F2 (fun x y => ∑ a, x a * y a)
    (by intro x y z; simp [add_mul, Finset.sum_add_distrib])
    (by intro a x y; simp [mul_assoc, ← Finset.mul_sum])
    (by intro x y z; simp [mul_add, Finset.sum_add_distrib])
    (by
      intro a x y
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [show ∀ k, x k * (a * y k) = a * (x k * y k) by intro k; ring]
      rw [← Finset.mul_sum])

theorem finiteDotForm_nondegenerate {A : Type*} [Fintype A] :
    (finiteDotForm (A := A)).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext a
    have h := hx (Pi.single a 1)
    simpa [finiteDotForm, Pi.single_apply, mul_ite] using h
  · intro x hx
    funext a
    have h := hx (Pi.single a 1)
    simpa [finiteDotForm, Pi.single_apply, ite_mul] using h

theorem finiteDotForm_isRefl {A : Type*} [Fintype A] :
    (finiteDotForm (A := A)).IsRefl := by
  intro x y h
  simpa [finiteDotForm, mul_comm] using h

/-- The full row span, retaining arbitrary redundant or repeated check rows. -/
def matrixRowSpan {A B : Type*} (H : A → B → F2) : Submodule F2 (B → F2) :=
  Submodule.span F2 (Set.range H)

theorem mem_orthogonal_matrixRowSpan_iff {A B : Type*} [Fintype B]
    (H : A → B → F2) (v : B → F2) :
    v ∈ (finiteDotForm (A := B)).orthogonal (matrixRowSpan H) ↔
      ∀ a : A, (∑ b : B, H a b * v b) = 0 := by
  constructor
  · intro hv a
    exact hv (H a) (Submodule.subset_span ⟨a, rfl⟩)
  · intro hv w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      exact hv a
    | zero =>
      change (∑ b : B, (0 : F2) * v b) = 0
      simp
    | add x y _ _ hx hy =>
      change (∑ b : B, x b * v b) = 0 at hx
      change (∑ b : B, y b * v b) = 0 at hy
      change (∑ b : B, (x b + y b) * v b) = 0
      simp only [add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a w _ hw =>
      change (∑ b : B, w b * v b) = 0 at hw
      change (∑ b : B, (a * w b) * v b) = 0
      simp only [mul_assoc, ← Finset.mul_sum, hw, mul_zero]

/-- Finite binary row space is exactly the annihilator of its ordinary kernel. -/
theorem mem_matrixRowSpan_iff {A B : Type*} [Fintype B]
    (H : A → B → F2) (w : B → F2) :
    w ∈ matrixRowSpan H ↔
      ∀ v : B → F2, (∀ a : A, (∑ b : B, H a b * v b) = 0) →
        (∑ b : B, w b * v b) = 0 := by
  have hdouble := LinearMap.BilinForm.orthogonal_orthogonal
    (finiteDotForm_nondegenerate (A := B)) (finiteDotForm_isRefl (A := B)) (matrixRowSpan H)
  rw [← hdouble]
  constructor
  · intro hw v hv
    have heq := hw v ((mem_orthogonal_matrixRowSpan_iff H v).mpr hv)
    change (∑ b : B, v b * w b) = 0 at heq
    simpa only [mul_comm] using heq
  · intro hw v hv
    have heq := hw v ((mem_orthogonal_matrixRowSpan_iff H v).mp hv)
    change (∑ b : B, v b * w b) = 0
    simpa only [mul_comm] using heq

section FiniteReflection
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- A physical X boundary in the middle map can only come from an original X boundary. -/
theorem liftX_reflects_rowSpan (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hw : liftX C L w ∈ matrixRowSpan (HXsub C L)) :
    w ∈ matrixRowSpan C.HX := by
  apply (mem_matrixRowSpan_iff C.HX w).mpr
  intro v hv
  have hphys := (mem_matrixRowSpan_iff (HXsub C L) (liftX C L w)).mp hw
    (liftZ C L v) (liftZ_preserves_cycles C L hodd v hv)
  rw [lift_pairing_eq C L hodd w v] at hphys
  exact hphys

/-- The dual boundary-reflection statement holds for the Z middle map. -/
theorem liftZ_reflects_rowSpan (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hw : liftZ C L w ∈ matrixRowSpan (HZsub C L)) :
    w ∈ matrixRowSpan C.HZ := by
  apply (mem_matrixRowSpan_iff C.HZ w).mpr
  intro v hv
  have hphys := (mem_matrixRowSpan_iff (HZsub C L) (liftZ C L w)).mp hw
    (liftX C L v) (liftX_preserves_cycles C L hodd v hv)
  have hpair : (∑ a : QSite C L, liftZ C L w a * liftX C L v a) = ∑ q : Q, w q * v q := by
    simpa only [mul_comm] using lift_pairing_eq C L hodd v w
  rw [hpair] at hphys
  exact hphys

theorem liftX_nonboundary (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hw : w ∉ matrixRowSpan C.HX) : liftX C L w ∉ matrixRowSpan (HXsub C L) :=
  fun h => hw (liftX_reflects_rowSpan C L hodd w h)

theorem liftZ_nonboundary (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hw : w ∉ matrixRowSpan C.HZ) : liftZ C L w ∉ matrixRowSpan (HZsub C L) :=
  fun h => hw (liftZ_reflects_rowSpan C L hodd w h)

/-- Every genuine original nontrivial pure-X cycle remains a nontrivial physical cycle. -/
theorem liftX_preserves_nontrivial_cycle (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : Q → F2)
    (hcycle : ∀ z : Z, (∑ q : Q, C.HZ z q * w q) = 0) (hboundary : w ∉ matrixRowSpan C.HX) :
    (∀ z : ZSite C L, (∑ q : QSite C L, HZsub C L z q * liftX C L w q) = 0) ∧
      liftX C L w ∉ matrixRowSpan (HXsub C L) :=
  ⟨liftX_preserves_cycles C L hodd w hcycle, liftX_nonboundary C L hodd w hboundary⟩

theorem liftZ_preserves_nontrivial_cycle (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : Q → F2)
    (hcycle : ∀ x : X, (∑ q : Q, C.HX x q * w q) = 0) (hboundary : w ∉ matrixRowSpan C.HZ) :
    (∀ x : XSite C L, (∑ q : QSite C L, HXsub C L x q * liftZ C L w q) = 0) ∧
      liftZ C L w ∉ matrixRowSpan (HZsub C L) :=
  ⟨liftZ_preserves_cycles C L hodd w hcycle, liftZ_nonboundary C L hodd w hboundary⟩

end FiniteReflection
end FractionalDimension.Subdivision