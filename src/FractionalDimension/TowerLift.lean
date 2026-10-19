import FractionalDimension.PrimePowerSL2Lift

namespace FractionalDimension.TowerLift
open Matrix
open scoped MatrixGroups
open FractionalDimension.PrimePowerSL2Count
open FractionalDimension.PrimePowerSL2Lift

def reduction {u v : ℕ} (huv : u ≤ v) : R v →+* R u :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right huv 1)) _

/-- Every element of the actual liftable orbit group lifts to every higher full SL₂ group. -/
theorem lift_to_higher {u v : ℕ} (huv : u ≤ v) (g : H u) :
    ∃ t : H v, SpecialLinearGroup.map (reduction huv) t.1 = g.1 := by
  obtain ⟨B,hB,h3⟩ := kernel_lift_in_Gamma_three u g
  let t : SL(2, R v) := SpecialLinearGroup.map (Int.castRingHom (R v)) B
  have ht : t ∈ H v := by
    change SpecialLinearGroup.map (PrimePowerSL2Count.reduction v) t = 1
    rw [← h3]
    ext i j
    simp [t, SpecialLinearGroup.map_apply_coe]
  refine ⟨⟨t,ht⟩, ?_⟩
  rw [← hB]
  ext i j
  simp [t, SpecialLinearGroup.map_apply_coe]
end FractionalDimension.TowerLift
