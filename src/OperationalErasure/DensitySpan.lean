import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Source-only density-state/all-matrix equivalence for an arbitrary complex
linear map on a genuine finite projection corner. Four positive squares suffice;
no spectral decomposition, KL hypothesis, or canonical decoder is assumed. -/
namespace OperationalErasure
open scoped BigOperators ComplexOrder
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

private def sq (A : Matrix α α ℂ) : Matrix α α ℂ := A * A.conjTranspose

/-- Complex polarization for matrices, with the adjoint convention explicit. -/
private theorem square_polarization (A B : Matrix α α ℂ) :
    (4 : ℂ) • (A * B.conjTranspose) =
      sq (A+B) - sq (A-B) + Complex.I • sq (A+Complex.I • B) -
        Complex.I • sq (A-Complex.I • B) := by
  ext i j
  change (4 : ℂ) * (∑ k, A i k * star (B j k)) =
    (∑ k, (A i k+B i k)*star (A j k+B j k)) -
    (∑ k, (A i k-B i k)*star (A j k-B j k)) +
    Complex.I * (∑ k, (A i k+Complex.I*B i k)*star (A j k+Complex.I*B j k)) -
    Complex.I * (∑ k, (A i k-Complex.I*B i k)*star (A j k-Complex.I*B j k))
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq] <;> ring

/-- A complex-linear map fixing every trace-one positive code matrix fixes every
positive code matrix. Normalization is derived from the actual positive trace;
the zero matrix is treated separately. -/
private theorem fixed_positive_of_fixed_density (Q : Matrix α α ℂ)
    (L : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ)
    (hL : ∀ ρ : Matrix α α ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
      Q * ρ * Q = ρ → L ρ = ρ)
    (ρ : Matrix α α ℂ) (hpos : ρ.PosSemidef) (hρ : Q * ρ * Q = ρ) : L ρ = ρ := by
  by_cases hz : ρ = 0
  · simpa only [hz, map_zero]
  have htrace : Matrix.trace ρ ≠ 0 := fun h => hz (hpos.trace_eq_zero_iff.mp h)
  obtain ⟨t, ht, he⟩ := (RCLike.nonneg_iff_exists_ofReal (K := ℂ)).mp hpos.trace_nonneg
  have htn : t ≠ 0 := by
    intro h
    apply htrace
    simpa [h] using he.symm
  let σ : Matrix α α ℂ := ((t⁻¹ : ℝ) : ℂ) • ρ
  have hσpos : σ.PosSemidef := hpos.smul
    ((RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr ht))
  have hσtrace : Matrix.trace σ = 1 := by
    rw [show Matrix.trace σ = ((t⁻¹ : ℝ) : ℂ) * Matrix.trace ρ by
      exact Matrix.trace_smul _ _]
    rw [← he]
    change ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ htn, Complex.ofReal_one]
  have hσsupport : Q * σ * Q = σ := by
    simp only [σ, Matrix.mul_smul, Matrix.smul_mul, hρ]
  have hσ := hL σ hσpos hσtrace hσsupport
  have hcoef : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ htn, Complex.ofReal_one]
  have hscale : (t : ℂ) • σ = ρ := by
    simp only [σ, smul_smul, hcoef, one_smul]
  calc
    L ρ = L ((t : ℂ) • σ) := congrArg L hscale.symm
    _ = (t : ℂ) • L σ := map_smul L _ _
    _ = (t : ℂ) • σ := congrArg (fun X => (t : ℂ) • X) hσ
    _ = ρ := hscale

/-- This is the states-only to all-complex-matrices bridge required by the
operational erasure iff. The only structural inputs describe the ACTUAL code
projection, and are discharged by the existing CSS projection theorems. -/
theorem fixed_density_iff_fixed_supported (Q : Matrix α α ℂ)
    (hself : Q.conjTranspose = Q) (hid : Q * Q = Q)
    (L : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) :
    (∀ ρ : Matrix α α ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
      Q * ρ * Q = ρ → L ρ = ρ) ↔
    (∀ ρ : Matrix α α ℂ, Q * ρ * Q = ρ → L ρ = ρ) := by
  constructor
  · intro hL ρ hρ
    have hleft : Q * ρ = ρ := by
      calc
        Q * ρ = Q * (Q * ρ * Q) := congrArg (fun X => Q * X) hρ.symm
        _ = (Q * Q) * ρ * Q := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hid, hρ]
    have hright : ρ * Q = ρ := by
      calc
        ρ * Q = (Q * ρ * Q) * Q := congrArg (fun X => X * Q) hρ.symm
        _ = Q * ρ * (Q * Q) := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hid, hρ]
    have hsquare (B : Matrix α α ℂ) (hB : Q * B = B) : L (sq B) = sq B := by
      have hb : B.conjTranspose * Q = B.conjTranspose := by
        simpa only [Matrix.conjTranspose_mul, hself] using congrArg Matrix.conjTranspose hB
      apply fixed_positive_of_fixed_density Q L hL _ (Matrix.posSemidef_self_mul_conjTranspose B)
      calc
        Q * sq B * Q = (Q * B) * (B.conjTranspose * Q) := by
          simp only [sq, Matrix.mul_assoc]
        _ = sq B := by rw [hB, hb]; rfl
    have h1 : L (sq (ρ+Q)) = sq (ρ+Q) :=
      hsquare _ (by simp only [Matrix.mul_add, hleft, hid])
    have h2 : L (sq (ρ-Q)) = sq (ρ-Q) :=
      hsquare _ (by simp only [Matrix.mul_sub, hleft, hid])
    have h3 : L (sq (ρ+Complex.I • Q)) = sq (ρ+Complex.I • Q) :=
      hsquare _ (by simp only [Matrix.mul_add, Matrix.mul_smul, hleft, hid])
    have h4 : L (sq (ρ-Complex.I • Q)) = sq (ρ-Complex.I • Q) :=
      hsquare _ (by simp only [Matrix.mul_sub, Matrix.mul_smul, hleft, hid])
    have hp : (4 : ℂ) • ρ = sq (ρ+Q)-sq (ρ-Q) +
        Complex.I • sq (ρ+Complex.I • Q)-Complex.I • sq (ρ-Complex.I • Q) := by
      simpa only [hself, hright] using square_polarization ρ Q
    have hf : L ((4 : ℂ) • ρ) = (4 : ℂ) • ρ := by
      rw [hp, map_sub, map_add, map_sub, map_smul, map_smul, h1, h2, h3, h4]
    have heq : (4 : ℂ) • L ρ = (4 : ℂ) • ρ := by
      simpa only [map_smul] using hf
    have hcancel := congrArg (fun X => (1/4 : ℂ) • X) heq
    simpa only [smul_smul, show (1/4 : ℂ)*4=1 by norm_num, one_smul] using hcancel
  · intro hL ρ _ _ hρ
    exact hL ρ hρ

end
end OperationalErasure
