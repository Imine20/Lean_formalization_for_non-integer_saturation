import FractionalDimension.LocalizedScale
import FractionalDimension.ExponentGap

open Filter

namespace FractionalDimension.LocalizedBound

/-- Positive distance scales and L tending to infinity imply the actual floor
radius is eventually at least six and comparable to L by explicit constants. -/
theorem eventual_floor_radius_scale
    (L : ℕ → ℝ) (d : ℕ → ℕ) (a cd Cd eta : ℝ)
    (ha : 0 < a) (hcd : 0 < cd) (hCd : 0 < Cd) (heta : 0 < eta)
    (hL : Tendsto L atTop atTop)
    (hLpos : ∀ᶠ m in atTop, 0 < L m)
    (hlower : ∀ᶠ m in atTop, cd*(L m)^a ≤ (d m:ℝ))
    (hupper : ∀ᶠ m in atTop, (d m:ℝ) ≤ Cd*(L m)^a) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ m in atTop,
      6 ≤ eta*(d m:ℝ)^(1/a) ∧
      6 ≤ ⌊eta*(d m:ℝ)^(1/a)⌋₊ ∧
      A*L m ≤ (⌊eta*(d m:ℝ)^(1/a)⌋₊ : ℝ) ∧
      (⌊eta*(d m:ℝ)^(1/a)⌋₊ : ℝ) ≤ B*L m := by
  let A := (eta/2)*cd^(1/a)
  let B := eta*Cd^(1/a)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hfactor : 0 < eta*cd^(1/a) := by positivity
  have hgrow : Tendsto (fun m => (eta*cd^(1/a))*L m) atTop atTop :=
    hL.const_mul_atTop hfactor
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hLpos,hlower,hupper,
    hgrow.eventually (eventually_ge_atTop (6:ℝ))] with m hLm hlo hup hlarge
  have hpowlo := Real.rpow_le_rpow (show 0 ≤ cd*(L m)^a by positivity)
    hlo (show 0 ≤ 1/a by positivity)
  rw [Real.mul_rpow hcd.le (Real.rpow_nonneg hLm.le a),
    rpow_then_reciprocal (L m) a hLm.le ha] at hpowlo
  have hpowup := Real.rpow_le_rpow (Nat.cast_nonneg (d m))
    hup (show 0 ≤ 1/a by positivity)
  rw [Real.mul_rpow hCd.le (Real.rpow_nonneg hLm.le a),
    rpow_then_reciprocal (L m) a hLm.le ha] at hpowup
  have hloEta := mul_le_mul_of_nonneg_left hpowlo heta.le
  have hupEta := mul_le_mul_of_nonneg_left hpowup heta.le
  have hscale : 6 ≤ eta*(d m:ℝ)^(1/a) := by nlinarith
  have hfloor := floor_scale_bounds eta (d m) a (by linarith)
  refine ⟨hscale, floor_scale_at_least_six eta (d m) a hscale, ?_, ?_⟩
  · change ((eta/2)*cd^(1/a))*L m ≤ _
    have h := mul_le_mul_of_nonneg_left hpowlo (show 0 ≤ eta/2 by positivity)
    nlinarith [hfloor.1]
  · change _ ≤ (eta*Cd^(1/a))*L m
    nlinarith [hfloor.2]

/-- The exact factor-two floor loss used in the family application is eventual;
it is derived, rather than added as an extra family assumption. -/
theorem eventual_floor_distance_half
    (L : ℕ → ℝ) (d : ℕ → ℕ) (a cd Cd eta : ℝ)
    (ha : 0 < a) (hcd : 0 < cd) (hCd : 0 < Cd) (heta : 0 < eta)
    (hL : Tendsto L atTop atTop)
    (hLpos : ∀ᶠ m in atTop, 0 < L m)
    (hlower : ∀ᶠ m in atTop, cd*(L m)^a ≤ (d m:ℝ))
    (hupper : ∀ᶠ m in atTop, (d m:ℝ) ≤ Cd*(L m)^a) :
    ∀ᶠ m in atTop,
      (eta/2)*(d m:ℝ)^(1/a) ≤ (⌊eta*(d m:ℝ)^(1/a)⌋₊ : ℝ) := by
  obtain ⟨A,B,_,_,h⟩ := eventual_floor_radius_scale L d a cd Cd eta
    ha hcd hCd heta hL hLpos hlower hupper
  filter_upwards [h] with m hm
  exact (floor_scale_bounds eta (d m) a (by linarith [hm.1])).1

end FractionalDimension.LocalizedBound