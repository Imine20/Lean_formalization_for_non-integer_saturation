import ConductorTower20261016.Mod3Transversal
import FractionalDimension.ConductorRestriction
import FractionalDimension.TowerLift

namespace ConductorTower20261016
open Matrix
open scoped MatrixGroups
open FractionalDimension.ConductorRestriction

/-- Every actual full prime-power group element has an integral determinant-one lift. -/
theorem integral_lift (n : ℕ) (g : G n) :
    ∃ B : SL(2, ℤ), SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n))) B = g := by
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    ext i j
    haveI : Subsingleton (ZMod (3^0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  | succ u =>
    let q := SpecialLinearGroup.map (FractionalDimension.PrimePowerSL2Count.reduction u) g
    obtain ⟨B, hB⟩ := Mod3Transversal.mod3_surjective q
    let b : G (u+1) := SpecialLinearGroup.map (Int.castRingHom (ZMod (3^(u+1)))) B
    have hb : SpecialLinearGroup.map (FractionalDimension.PrimePowerSL2Count.reduction u) b = q := by
      rw [← hB]
      ext i j
      simp [b, Mod3Transversal.mod3, SpecialLinearGroup.map_apply_coe]
    have hk : g * b⁻¹ ∈ FractionalDimension.PrimePowerSL2Count.H u := by
      change SpecialLinearGroup.map (FractionalDimension.PrimePowerSL2Count.reduction u) (g * b⁻¹) = 1
      simp [hb, ← show SpecialLinearGroup.map (FractionalDimension.PrimePowerSL2Count.reduction u) g = q from rfl]
    obtain ⟨C, hC⟩ := FractionalDimension.PrimePowerSL2Lift.kernel_lift u ⟨g * b⁻¹, hk⟩
    refine ⟨C * B, ?_⟩
    rw [map_mul, hC]
    change g * b⁻¹ * b = g
    simp

/-- Canonical reduction is surjective, including the trivial level zero. -/
theorem reduction_surjective {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (reduction hmn) := by
  intro g
  obtain ⟨B, hB⟩ := integral_lift m g
  refine ⟨SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n))) B, ?_⟩
  rw [← hB]
  ext i j
  simp [reduction, ringReduction, SpecialLinearGroup.map_apply_coe]

end ConductorTower20261016
