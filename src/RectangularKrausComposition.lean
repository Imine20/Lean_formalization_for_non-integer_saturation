import KrausCompletion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Generic finite rectangular Kraus composition. Every condition is an
intermediate algebraic fact, discharged by actual CSS recovery and insertion
matrices in the final application. -/
namespace CSSRectangularRecovery
noncomputable section
open CSSRecoveryCompletion
open scoped BigOperators ComplexOrder
variable {α β γ ι τ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype ι] [Fintype τ]

def composeKraus (K : ι → Matrix γ β ℂ) (V : τ → Matrix β α ℂ) (q : ℂ) :
    ι × τ → Matrix γ α ℂ := fun it => q • (K it.1 * V it.2)

omit [Fintype α] [Fintype ι] [Fintype τ] in
lemma composeKraus_square (K : ι → Matrix γ β ℂ) (V : τ → Matrix β α ℂ)
    (q : ℂ) (i : ι) (t : τ) :
    (composeKraus K V q (i,t)).conjTranspose * composeKraus K V q (i,t) =
      (star q*q) • ((V t).conjTranspose * ((K i).conjTranspose*K i) * V t) := by
  simp only [composeKraus,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,mul_comm q (star q)]

omit [Fintype α] in
lemma composeKraus_complete [DecidableEq α] [DecidableEq β]
    (K : ι → Matrix γ β ℂ) (V : τ → Matrix β α ℂ) (q : ℂ)
    (hK : ∑ i, (K i).conjTranspose*K i = 1)
    (hV : ∀ t, (V t).conjTranspose*V t = 1)
    (hq : star q*q*(Fintype.card τ : ℂ)=1) :
    (∑ it, (composeKraus K V q it).conjTranspose*composeKraus K V q it) = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [composeKraus_square]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  have hi (t : τ) :
      (∑ i, (V t).conjTranspose*((K i).conjTranspose*K i)*V t) = 1 := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hK,Matrix.mul_one,hV]
  simp_rw [hi]
  ext a b
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  by_cases hab : a=b
  · subst b
    simpa using hq
  · simp [hab]

omit [Fintype γ] in
lemma composeKraus_channel (K : ι → Matrix γ β ℂ) (V : τ → Matrix β α ℂ)
    (q : ℂ) (ρ : Matrix α α ℂ) :
    krausMap (composeKraus K V q) ρ = (q*star q) • krausMap K (krausMap V ρ) := by
  classical
  simp only [krausMap,composeKraus,Fintype.sum_prod_type,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Finset.smul_sum,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc,mul_comm q (star q)]

/-- The literal inverse square root of a positive finite computational dimension. -/
def dimensionScale (d : ℕ) : ℂ := ((Real.sqrt (d : ℝ))⁻¹ : ℝ)

lemma dimensionScale_normalizes (d : ℕ) (hd : 0<d) :
    star (dimensionScale d)*dimensionScale d*(d : ℂ)=1 := by
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  have hs : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  unfold dimensionScale
  rw [Complex.star_def,Complex.conj_ofReal]
  norm_cast
  field_simp
  exact (Real.sq_sqrt hp.le).symm

lemma dimensionScale_square (d : ℕ) (hd : 0<d) :
    dimensionScale d*star (dimensionScale d)=(d : ℂ)⁻¹ := by
  have hn : (d : ℂ)≠0 := by exact_mod_cast hd.ne'
  apply mul_right_cancel₀ hn
  rw [mul_comm (dimensionScale d) (star (dimensionScale d)),
    dimensionScale_normalizes d hd,inv_mul_cancel₀ hn]

end
end CSSRectangularRecovery
