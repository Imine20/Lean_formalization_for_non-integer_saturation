import LocalCompression
import Bridge.NormalizedBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import KrausCompletion

/-! Actual computational matrices and CSS code projections. No recovery
or syndrome-decomposition premise is introduced. -/
namespace CSSErrorSectors
noncomputable section
open CSSHilbert FractionalDimension
open scoped BigOperators
variable {n : ℕ}

abbrev Op := Module.End ℂ (Hilbert n)
abbrev Mat := Matrix (Bits n) (Bits n) ℂ

def matrixEquiv : Op (n := n) ≃⋆ₐ[ℂ] Mat (n := n) :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Bits n) ℂ)

@[simp] lemma matrixEquiv_mul (A B : Op (n := n)) :
    matrixEquiv (A * B) = matrixEquiv A * matrixEquiv B := map_mul _ _ _
@[simp] lemma matrixEquiv_star (A : Op (n := n)) :
    matrixEquiv (star A) = (matrixEquiv A).conjTranspose := map_star _ _
@[simp] lemma matrixEquiv_one : matrixEquiv (1 : Op (n := n)) = 1 := map_one _
@[simp] lemma matrixEquiv_zero : matrixEquiv (0 : Op (n := n)) = 0 := map_zero _

lemma X_star (a : Bits n) : star (X a) = X a := by
  apply LinearMap.IsSymmetric.adjoint_eq
  intro f g
  have h := X_inner a f (X a g)
  have he : X a (X a g) = g := LinearMap.congr_fun (X_involution a) g
  rw [he] at h
  exact h

lemma Z_star (b : Bits n) : star (Z b) = Z b := by
  apply LinearMap.IsSymmetric.adjoint_eq
  intro f g
  have h := Z_inner b f (Z b g)
  have he : Z b (Z b g) = g := LinearMap.congr_fun (Z_involution b) g
  rw [he] at h
  exact h

lemma P_star (a b : Bits n) : star (P a b) = (Z b) * (X a) := by
  change star ((X a) * (Z b)) = _
  rw [star_mul, X_star, Z_star]

@[simp] lemma P_star_mul (a b : Bits n) : star (P a b) * P a b = 1 := by
  rw [P_star]
  change Z b * X a * (X a * Z b) = 1
  rw [← mul_assoc, mul_assoc (Z b) (X a) (X a)]
  have hx : X a * X a = 1 := X_involution a
  have hz : Z b * Z b = 1 := Z_involution b
  rw [hx, mul_one, hz]

@[simp] lemma P_mul_star (a b : Bits n) : P a b * star (P a b) = 1 := by
  rw [P_star]
  change X a * Z b * (Z b * X a) = 1
  rw [← mul_assoc, mul_assoc (X a) (Z b) (Z b)]
  have hx : X a * X a = 1 := X_involution a
  have hz : Z b * Z b = 1 := Z_involution b
  rw [hz, mul_one, hx]

/-- Exact signed XZ product; the two factors need not be Hermitian. -/
lemma P_star_mul_P (a b c d : Bits n) :
    star (P a b) * P c d = sign (dot b (a+c)) • P (a+c) (b+d) := by
  rw [P_star]
  ext f x
  simp only [Module.End.mul_apply, X_apply, Z_apply, P_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    dot_add_left, dot_add_right, sign_add]
  rw [show x+(a+c)=x+a+c by abel]
  ring_nf
  simp only [pow_two, sign_sq, mul_one]

def codeProjection (CX CZ : Submodule (ZMod 2) (Bits n)) : Op (n := n) :=
  (cosetCode CX CZ).starProjection.toLinearMap

@[simp] lemma codeProjection_self (CX CZ : Submodule (ZMod 2) (Bits n)) :
    star (codeProjection CX CZ) = codeProjection CX CZ :=
  (cosetCode CX CZ).starProjection_isSymmetric.adjoint_eq

@[simp] lemma codeProjection_sq (CX CZ : Submodule (ZMod 2) (Bits n)) :
    codeProjection CX CZ * codeProjection CX CZ = codeProjection CX CZ := by
  apply LinearMap.ext
  intro f
  exact (cosetCode CX CZ).starProjection_mem_subspace_eq_self
    ((cosetCode CX CZ).orthogonalProjection f)

lemma codeProjection_mem (CX CZ : Submodule (ZMod 2) (Bits n)) (f : Hilbert n) :
    codeProjection CX CZ f ∈ cosetCode CX CZ :=
  (cosetCode CX CZ).starProjection_apply_mem f

lemma codeProjection_on_code (CX CZ : Submodule (ZMod 2) (Bits n))
    (f : cosetCode CX CZ) : codeProjection CX CZ f = f :=
  (cosetCode CX CZ).starProjection_mem_subspace_eq_self f

/-- An actual binary stabilizer fixes the full code-projection range. -/
lemma stabilizer_times_projection (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (ha : a ∈ CX) (hb : b ∈ CZ) :
    P a b * codeProjection CX CZ = codeProjection CX CZ := by
  apply LinearMap.ext
  intro f
  exact stabilizer_identity CX CZ a b ha hb
    ⟨codeProjection CX CZ f, codeProjection_mem CX CZ f⟩

/-- Noncentralizing actual Pauli operators have zero full-space sandwich. -/
lemma noncentralizer_sandwich_zero (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (hc : ¬(a ∈ perp CZ ∧ b ∈ perp CX)) :
    codeProjection CX CZ * P a b * codeProjection CX CZ = 0 := by
  apply LinearMap.ext
  intro f
  have h := LinearMap.congr_fun (compression_zero CX CZ a b hc)
    (⟨codeProjection CX CZ f, codeProjection_mem CX CZ f⟩ : cosetCode CX CZ)
  exact congrArg Subtype.val h

/-- A genuine unit code vector exists for every orthogonal CSS pair, including n=0. -/
def codeUnitVector (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ) : Hilbert n :=
  (normalizedBasis CX CZ h 0).val

lemma codeUnitVector_mem (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ) :
    codeUnitVector CX CZ h ∈ cosetCode CX CZ := (normalizedBasis CX CZ h 0).property

lemma codeUnitVector_norm (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ) :
    ‖codeUnitVector CX CZ h‖ = 1 :=
  (normalizedBasis_orthonormal CX CZ h).norm_eq_one 0

lemma codeProjection_ne_zero (CX CZ : Submodule (ZMod 2) (Bits n))
    (h : CX ≤ perp CZ) : codeProjection CX CZ ≠ 0 := by
  intro hz
  have hf := codeProjection_on_code CX CZ (normalizedBasis CX CZ h 0)
  rw [hz] at hf
  have hn := codeUnitVector_norm CX CZ h
  have he : codeUnitVector CX CZ h = 0 := hf.symm
  rw [he, norm_zero] at hn
  exact zero_ne_one hn

end
end CSSErrorSectors
