import FractionalDimension.ConductorFourierRestriction
import FractionalDimension.PrimitiveOrbit
import FractionalDimension.TowerLift

set_option maxHeartbeats 400000

namespace FractionalDimension.ConductorCharacters
open Matrix ConductorRestriction ConductorAlgebra
open scoped MatrixGroups

def matrixOf (k : ℕ) (A : C k) : M₂ (ZMod (3^k)) := traceless A.1 A.2.1 A.2.2

def coefficients {R : Type*} (M : M₂ R) : R × R × R := (M 0 0, M 0 1, M 1 0)

@[simp] theorem coefficients_matrixOf (k : ℕ) (A : C k) : coefficients (matrixOf k A) = A := by
  rcases A with ⟨a,b,c⟩
  rfl

theorem matrixOf_injective (k : ℕ) : Function.Injective (matrixOf k) := by
  intro A B h
  simpa using congrArg coefficients h

theorem matrixOf_of_trace_zero (k : ℕ) (M : M₂ (ZMod (3^k))) (hM : M.trace = 0) :
    matrixOf k (coefficients M) = M := by
  have hh : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf, coefficients, traceless]
  linear_combination -hh

@[simp] theorem trace_matrixOf (k : ℕ) (A : C k) : (matrixOf k A).trace = 0 := by
  simp [matrixOf, traceless, Matrix.trace, Fin.sum_univ_two]

def conjugate (k : ℕ) (g : G k) (A : C k) : C k :=
  coefficients ((g : M₂ _) * matrixOf k A * ((g⁻¹ : G k) : M₂ _))

theorem matrixOf_conjugate (k : ℕ) (g : G k) (A : C k) :
    matrixOf k (conjugate k g A) = (g : M₂ _) * matrixOf k A * ((g⁻¹ : G k) : M₂ _) := by
  apply matrixOf_of_trace_zero
  rw [Matrix.trace_mul_cycle]
  simp only [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
    one_mul, trace_matrixOf]

theorem pairing_trace (k : ℕ) (A X : C k) :
    pairing k A X = (matrixOf k A * matrixOf k X).trace := by
  simp [pairing, matrixOf, traceless, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Cyclicity fixes the transport convention: weights move by g A g⁻¹. -/
theorem pairing_conjugate (k : ℕ) (g : G k) (A X : C k) :
    pairing k (conjugate k g A) X = pairing k A (conjugate k g⁻¹ X) := by
  simp only [pairing_trace, matrixOf_conjugate, inv_inv]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (g : M₂ (ZMod (3^k)))]
  simp only [Matrix.mul_assoc]

theorem coordinate_mul (l k : ℕ) (hkl : k ≤ l) (x : ZMod (3^k))
    (r : ZMod (3^(l+k))) :
    (HalfLevelCoordinates.coordinate l k (x * ringReduction (by omega : k ≤ l+k) r) :
      ZMod (3^(l+k))) = (HalfLevelCoordinates.coordinate l k x : ZMod (3^(l+k))) * r := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
  rw [map_intCast, ← Int.cast_mul, HalfLevelCoordinates.coordinate_intCast,
    HalfLevelCoordinates.coordinate_intCast]
  push_cast
  ring

def embedMatrix (l k : ℕ) (M : M₂ (ZMod (3^k))) : M₂ (ZMod (3^(l+k))) :=
  fun i j => HalfLevelCoordinates.coordinate l k (M i j)

theorem embed_mul_right (l k : ℕ) (hkl : k ≤ l) (M : M₂ (ZMod (3^k)))
    (B : M₂ (ZMod (3^(l+k)))) :
    embedMatrix l k (M * B.map (ringReduction (by omega : k ≤ l+k))) = embedMatrix l k M * B := by
  ext i j
  simp only [embedMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  rw [map_add]
  change _ + _ = _
  rw [coordinate_mul l k hkl, coordinate_mul l k hkl]

theorem embed_mul_left (l k : ℕ) (hkl : k ≤ l) (M : M₂ (ZMod (3^k)))
    (B : M₂ (ZMod (3^(l+k)))) :
    embedMatrix l k (B.map (ringReduction (by omega : k ≤ l+k)) * M) = B * embedMatrix l k M := by
  ext i j
  simp only [embedMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  rw [map_add]
  change _ + _ = _
  rw [mul_comm ((ringReduction _) _) (M _ _), mul_comm ((ringReduction _) _) (M _ _),
    coordinate_mul l k hkl, coordinate_mul l k hkl]
  ring

theorem kernel_matrix_embed (l k : ℕ) (hkl : k ≤ l) (X : C k) :
    ((HalfLevelCoordinates.kernelEquiv l k hkl (Multiplicative.ofAdd X)).val : M₂ _) =
      1 + embedMatrix l k (matrixOf k X) := by
  rcases X with ⟨a,b,c⟩
  rw [HalfLevelCoordinates.kernelEquiv_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedMatrix, matrixOf, traceless, HalfLevelCoordinates.coordinate_value,
      ← HalfLevelCoordinates.coordinate_value l k a]

/-- Actual coordinate equivariance for conjugation by an arbitrary higher-level element. -/
theorem kernel_conjugate (l k : ℕ) (hkl : k ≤ l) (g : G (l+k)) (X : C k) :
    (HalfLevelCoordinates.kernelEquiv l k hkl
      (Multiplicative.ofAdd (conjugate k (reduction (by omega : k ≤ l+k) g) X))).val =
      g * (HalfLevelCoordinates.kernelEquiv l k hkl (Multiplicative.ofAdd X)).val * g⁻¹ := by
  apply SpecialLinearGroup.ext
  intro i j
  have hh : ((HalfLevelCoordinates.kernelEquiv l k hkl
      (Multiplicative.ofAdd (conjugate k (reduction (by omega : k ≤ l+k) g) X))).val : M₂ (ZMod (3^(l+k)))) =
      (g : M₂ (ZMod (3^(l+k)))) *
        ((HalfLevelCoordinates.kernelEquiv l k hkl (Multiplicative.ofAdd X)).val : M₂ (ZMod (3^(l+k)))) *
          ((g⁻¹ : G (l+k)) : M₂ (ZMod (3^(l+k)))) := by
    rw [kernel_matrix_embed, matrixOf_conjugate,
      ← (reduction (by omega : k ≤ l+k)).map_inv g]
    change 1 + embedMatrix l k
      ((g : M₂ (ZMod (3^(l+k)))).map (ringReduction (by omega : k ≤ l+k)) * matrixOf k X *
        ((g⁻¹ : G (l+k)) : M₂ (ZMod (3^(l+k)))).map (ringReduction (by omega : k ≤ l+k))) = _
    rw [embed_mul_right l k hkl, embed_mul_left l k hkl, kernel_matrix_embed]
    simp only [mul_add, add_mul, mul_one]
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  exact congrArg (fun M : M₂ _ => M i j) hh

end FractionalDimension.ConductorCharacters
