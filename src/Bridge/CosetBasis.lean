import Bridge.Detectability
import Mathlib.Analysis.InnerProductSpace.Orthonormal

set_option maxHeartbeats 1000000
namespace CSSHilbert
noncomputable section
open scoped BigOperators
variable {n : ℕ} (CX CZ : Submodule (ZMod 2) (Bits n))
local instance cosetDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The quotient delta basis, extended by zero to actual computational amplitudes. -/
def cosetBasis (h : CX ≤ perp CZ) : Module.Basis (Cosets CX CZ) ℂ (cosetCode CX CZ) :=
  (Pi.basisFun ℂ (Cosets CX CZ)).map (cosetEquiv CX CZ h).symm

theorem cosetBasis_apply (h : CX ≤ perp CZ) (q : Cosets CX CZ) (x : Bits n) :
    (cosetBasis CX CZ h q).val x =
    if hx : x ∈ perp CZ then
      (if (Submodule.Quotient.mk ⟨x,hx⟩ : Cosets CX CZ) = q then 1 else 0) else 0 := by
  change (extend CX CZ h (Pi.basisFun ℂ (Cosets CX CZ) q)).val x = _
  simp only [extend, Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- Every quotient fiber has exactly |CX| computational states. -/
def fiberEquiv (h : CX ≤ perp CZ) (x : perp CZ) :
    CX ≃ {y : Bits n // ∃ hy : y ∈ perp CZ,
      (Submodule.Quotient.mk ⟨y,hy⟩ : Cosets CX CZ) = Submodule.Quotient.mk x} where
  toFun a := ⟨x.val+a.val, ⟨(perp CZ).add_mem x.property (h a.property), by
    apply (Submodule.Quotient.eq _).mpr
    change x.val+a.val-x.val ∈ CX
    simpa using a.property⟩⟩
  invFun y := ⟨y.val-x.val, by
    obtain ⟨hy,he⟩ := y.property
    exact (Submodule.Quotient.eq (restrictedX CX CZ)).mp he⟩
  left_inv a := by apply Subtype.ext; dsimp; abel
  right_inv y := by apply Subtype.ext; dsimp; abel

theorem fiber_card (h : CX ≤ perp CZ) (q : Cosets CX CZ) :
    Nat.card {y : Bits n // ∃ hy : y ∈ perp CZ,
      (Submodule.Quotient.mk ⟨y,hy⟩ : Cosets CX CZ) = q} = Nat.card CX := by
  induction q using Submodule.Quotient.induction_on with
  | H x => exact (Nat.card_congr (fiberEquiv CX CZ h x)).symm

theorem cosetBasis_inner (h : CX ≤ perp CZ) (q r : Cosets CX CZ) :
    inner ℂ (cosetBasis CX CZ h q) (cosetBasis CX CZ h r) =
      if q=r then (Nat.card CX : ℂ) else 0 := by
  change inner ℂ (cosetBasis CX CZ h q).val (cosetBasis CX CZ h r).val = _
  rw [PiLp.inner_apply]
  simp only [cosetBasis_apply]
  by_cases hqr : q=r
  · subst r
    simp only [if_pos rfl]
    have he : (∑ x : Bits n, inner ℂ
      (if hx : x ∈ perp CZ then (if (Submodule.Quotient.mk ⟨x,hx⟩ : Cosets CX CZ) = q then (1:ℂ) else 0) else 0)
      (if hx : x ∈ perp CZ then (if (Submodule.Quotient.mk ⟨x,hx⟩ : Cosets CX CZ) = q then (1:ℂ) else 0) else 0)) =
      ∑ x : Bits n, if (∃ hx : x ∈ perp CZ,
        (Submodule.Quotient.mk ⟨x,hx⟩ : Cosets CX CZ) = q) then (1:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp_all
    rw [he]
    rw [Finset.sum_boole]
    have hc := fiber_card CX CZ h q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact_mod_cast hc
  · simp only [if_neg hqr]
    apply Finset.sum_eq_zero
    intro x _
    split_ifs <;> simp_all

/-- Uniform positive real normalization; no choice of Hilbert basis is assumed. -/
def amplitude : ℂ := ((Real.sqrt (Nat.card CX))⁻¹ : ℝ)
def normalizedCoset (h : CX ≤ perp CZ) (q : Cosets CX CZ) : cosetCode CX CZ :=
  amplitude CX • cosetBasis CX CZ h q

end
end CSSHilbert
