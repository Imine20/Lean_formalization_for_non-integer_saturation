import FractionalDimension.PrimePowerSL2Count

namespace FractionalDimension.PrimePowerSL2Lift
open Matrix
open scoped MatrixGroups
open FractionalDimension.PrimePowerSL2Count

/-- Upper and lower elementary matrices, in the genuine special linear group. -/
def U {S : Type*} [CommRing S] (t : S) : SL(2, S) :=
  ⟨!![1, t; 0, 1], by simp⟩
def L {S : Type*} [CommRing S] (t : S) : SL(2, S) :=
  ⟨!![1, 0; t, 1], by simp⟩

@[simp] theorem map_U {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (t : S) : SpecialLinearGroup.map f (U t) = U (f t) := by
  apply SpecialLinearGroup.ext
  intro i j
  change f ((!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) S) i j) =
    (!![1, f t; 0, 1] : Matrix (Fin 2) (Fin 2) T) i j
  fin_cases i <;> fin_cases j <;> simp
@[simp] theorem map_L {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (t : S) : SpecialLinearGroup.map f (L t) = L (f t) := by
  apply SpecialLinearGroup.ext
  intro i j
  change f ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) S) i j) =
    (!![1, 0; f t, 1] : Matrix (Fin 2) (Fin 2) T) i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit four-factor diagonal identity, fixing the product order. -/
theorem diagonal_factorization {S : Type*} [CommRing S] (a v : S) (h : a * v = 1) :
    ((U (a - 1) * L 1 * U (v - 1) * L (-a) : SL(2, S)) : Matrix (Fin 2) (Fin 2) S) =
      !![a, 0; 0, v] := by
  change ((!![1, a - 1; 0, 1] : Matrix (Fin 2) (Fin 2) S) *
    !![1, 0; 1, 1] * !![1, v - 1; 0, 1] * !![1, 0; -a, 1]) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h | linear_combination -h | linear_combination a * h

/-- The six elementary factors of the count module's actual matrix. -/
theorem fromParameters_factorization (u : ℕ) (p : A u × K u × K u) :
    (fromParameters u p).val =
      L (p.2.2.val * p.1.val⁻¹) *
      (U (p.1.val - 1) * L 1 * U (p.1.val⁻¹ - 1) * L (-p.1.val)) *
      U (p.1.val⁻¹ * p.2.1.val) := by
  have hu := unit_of_reduction_one u p.1.val p.1.property
  have hi := ZMod.mul_inv_of_unit p.1.val hu
  apply SpecialLinearGroup.ext
  intro i j
  change (!![p.1.val, p.2.1.val; p.2.2.val,
    p.1.val⁻¹ * (1 + p.2.1.val * p.2.2.val)] : Matrix (Fin 2) (Fin 2) (R u)) i j = _
  simp only [SpecialLinearGroup.coe_mul, diagonal_factorization _ _ hi]
  fin_cases i <;> fin_cases j <;>
    simp [U, L] <;>
    first | ring1 | (solve | linear_combination -p.2.1.val * hi) |
      (solve | linear_combination -p.2.2.val * hi) |
      (solve | linear_combination -(p.1.val⁻¹ * p.2.1.val * p.2.2.val) * hi)

/-- Every finite elementary upper matrix has an integral determinant-one lift. -/
theorem U_lift (u : ℕ) (t : R u) :
    ∃ B : SL(2, ℤ), SpecialLinearGroup.map (Int.castRingHom (R u)) B = U t := by
  refine ⟨U (t.val : ℤ), ?_⟩
  simp
/-- Every finite elementary lower matrix has an integral determinant-one lift. -/
theorem L_lift (u : ℕ) (t : R u) :
    ∃ B : SL(2, ℤ), SpecialLinearGroup.map (Int.castRingHom (R u)) B = L t := by
  refine ⟨L (t.val : ℤ), ?_⟩
  simp

/-- Every element of the genuine principal congruence kernel lifts to integral SL₂. -/
theorem kernel_lift (u : ℕ) (g : H u) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (3 ^ (u + 1)))) B = g.val := by
  let p := kernelEquiv u g
  have hg : (fromParameters u p).val = g.val :=
    congrArg Subtype.val ((kernelEquiv u).symm_apply_apply g)
  obtain ⟨B₁, h₁⟩ := L_lift u (p.2.2.val * p.1.val⁻¹)
  obtain ⟨B₂, h₂⟩ := U_lift u (p.1.val - 1)
  obtain ⟨B₃, h₃⟩ := L_lift u 1
  obtain ⟨B₄, h₄⟩ := U_lift u (p.1.val⁻¹ - 1)
  obtain ⟨B₅, h₅⟩ := L_lift u (-p.1.val)
  obtain ⟨B₆, h₆⟩ := U_lift u (p.1.val⁻¹ * p.2.1.val)
  refine ⟨B₁ * (B₂ * B₃ * B₄ * B₅) * B₆, ?_⟩
  simp only [map_mul, h₁, h₂, h₃, h₄, h₅, h₆]
  exact (fromParameters_factorization u p).symm.trans hg

/-- The integral lift automatically lies in the principal congruence subgroup Γ(3). -/
theorem kernel_lift_in_Gamma_three (u : ℕ) (g : H u) :
    ∃ B : SL(2, ℤ),
      SpecialLinearGroup.map (Int.castRingHom (R u)) B = g.val ∧
      SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) B = 1 := by
  obtain ⟨B, hb⟩ := kernel_lift u g
  refine ⟨B, hb, ?_⟩
  have hg : SpecialLinearGroup.map (reduction u) g.val = 1 := g.property
  rw [← hb] at hg
  have hc : SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) B =
      SpecialLinearGroup.map (reduction u)
        (SpecialLinearGroup.map (Int.castRingHom (R u)) B) := by
    ext i j
    simp [SpecialLinearGroup.map_apply_coe]
  exact hc.trans hg

#print axioms diagonal_factorization
#print axioms fromParameters_factorization
#print axioms U_lift
#print axioms L_lift
#print axioms kernel_lift
#print axioms kernel_lift_in_Gamma_three
end FractionalDimension.PrimePowerSL2Lift
