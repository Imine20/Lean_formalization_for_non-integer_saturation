import Bridge.CosetBasis
namespace CSSHilbert
noncomputable section
variable {n : ℕ} (CX CZ : Submodule (ZMod 2) (Bits n))
local instance normalizedDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem amplitude_ne_zero : amplitude CX ≠ 0 := by
  have hc : (0:ℝ) < Nat.card CX := by exact_mod_cast Nat.card_pos (α := CX)
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hc)))

theorem amplitude_normalizes : amplitude CX * star (amplitude CX) * (Nat.card CX : ℂ) = 1 := by
  have hc : (0:ℝ) < Nat.card CX := by exact_mod_cast Nat.card_pos (α := CX)
  have hs : Real.sqrt (Nat.card CX) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  change (↑((Real.sqrt (Nat.card CX))⁻¹) : ℂ) * star (↑((Real.sqrt (Nat.card CX))⁻¹) : ℂ) *
    (Nat.card CX : ℂ) = 1
  rw [Complex.star_def, Complex.conj_ofReal]
  norm_cast
  field_simp
  exact (Real.sq_sqrt hc.le).symm

theorem scaled_orthonormal {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq ι] (v : ι → E) (s m : ℂ)
    (hi : ∀ q r, inner ℂ (v q) (v r) = if q=r then m else 0)
    (hn : s * star s * m = 1) : Orthonormal ℂ (fun q => s • v q) := by
  apply orthonormal_iff_ite.mpr
  intro q r
  rw [inner_smul_left, inner_smul_right, hi]
  by_cases he : q=r
  · rw [if_pos he, if_pos he, ← mul_assoc]
    change star s * s * m = 1
    rw [mul_comm (star s) s, hn]
  · rw [if_neg he, if_neg he, mul_zero, mul_zero]

theorem normalizedCoset_orthonormal (h : CX ≤ perp CZ) :
    Orthonormal ℂ (normalizedCoset CX CZ h) :=
  scaled_orthonormal (cosetBasis CX CZ h) (amplitude CX) (Nat.card CX)
    (cosetBasis_inner CX CZ h) (amplitude_normalizes CX)

/-- A basis whose actual amplitudes are |CX|^(-1/2) on one coset and zero elsewhere. -/
def normalizedBasis (h : CX ≤ perp CZ) :
    Module.Basis (Cosets CX CZ) ℂ (cosetCode CX CZ) :=
  (cosetBasis CX CZ h).isUnitSMul (fun _ => isUnit_iff_ne_zero.mpr (amplitude_ne_zero CX))

theorem normalizedBasis_apply (h : CX ≤ perp CZ) (q : Cosets CX CZ) :
    normalizedBasis CX CZ h q = normalizedCoset CX CZ h q := by
  exact Module.Basis.isUnitSMul_apply _ _

theorem normalizedBasis_orthonormal (h : CX ≤ perp CZ) :
    Orthonormal ℂ (normalizedBasis CX CZ h) := by
  have he : ⇑(normalizedBasis CX CZ h) = normalizedCoset CX CZ h := funext (normalizedBasis_apply CX CZ h)
  rw [he]
  exact normalizedCoset_orthonormal CX CZ h
end
end CSSHilbert
