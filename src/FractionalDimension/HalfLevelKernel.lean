import FractionalDimension.SquareZeroKernel
import Mathlib.GroupTheory.Index

namespace FractionalDimension.HalfLevelKernel
open Matrix
open scoped MatrixGroups
instance powThreeNeZero (n : ℕ) : NeZero (3^n) := ⟨by positivity⟩

def reduction (l k : ℕ) : ZMod (3^(l+k)) →+* ZMod (3^l) :=
  ZMod.castHom (pow_dvd_pow 3 (by omega : l ≤ l+k)) _

abbrev J (l k : ℕ) := SquareZeroKernel.J (reduction l k)
abbrev K (l k : ℕ) := SquareZeroKernel.Kernel (reduction l k)

theorem val_divisible (l k : ℕ) (x : J l k) : 3^l ∣ x.val.val := by
  have hx : reduction l k x.val = 0 := x.2
  rw [← ZMod.natCast_zmod_val x.val, map_natCast] at hx
  exact (ZMod.natCast_eq_zero_iff _ _).mp hx

theorem square_zero (l k : ℕ) (hkl : k ≤ l) (x y : J l k) :
    (x : ZMod (3^(l+k))) * y = 0 := by
  have hd : 3^(l+k) ∣ x.val.val * y.val.val := by
    apply dvd_trans (pow_dvd_pow 3 (by omega : l+k ≤ l+l))
    rw [pow_add]
    exact Nat.mul_dvd_mul (val_divisible l k x) (val_divisible l k y)
  rw [← ZMod.natCast_zmod_val x.val, ← ZMod.natCast_zmod_val y.val,
    ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact hd

/-- The actual half-level SL₂ kernel is an additive three-coordinate group. -/
def kernelEquiv (l k : ℕ) (hkl : k ≤ l) :
    Multiplicative (J l k × J l k × J l k) ≃* K l k :=
  SquareZeroKernel.kernelMulEquiv (reduction l k) (square_zero l k hkl)

theorem commutative (l k : ℕ) (hkl : k ≤ l) (g t : K l k) : g*t = t*g :=
  SquareZeroKernel.kernel_commutative (reduction l k) (square_zero l k hkl) g t

theorem card_J (l k : ℕ) : Nat.card (J l k) = 3^k := by
  have hr : (reduction l k).toAddMonoidHom.range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr (ZMod.castHom_surjective
      (pow_dvd_pow 3 (by omega : l ≤ l+k)))
  have hc := (J l k).card_mul_index
  rw [AddSubgroup.index_ker, hr] at hc
  rw [Nat.card_congr (AddSubgroup.topEquiv :
    (⊤ : AddSubgroup (ZMod (3^l))) ≃+ ZMod (3^l)).toEquiv,
    Nat.card_zmod, Nat.card_zmod] at hc
  have hc' : Nat.card (J l k) * 3^l = 3^l * 3^k := hc.trans (pow_add 3 l k)
  have hp : 0 < 3^l := by positivity
  nlinarith

theorem card_K (l k : ℕ) (hkl : k ≤ l) : Nat.card (K l k) = 3^(3*k) := by
  rw [SquareZeroKernel.card_kernel (reduction l k) (square_zero l k hkl), card_J,
    ← pow_mul]
  congr 1
  omega

/-- Both floor/ceiling half levels, including n=2, meet the square-zero range. -/
theorem floor_half_range (n : ℕ) : n/2 ≤ n-n/2 ∧ (n-n/2)+n/2 = n := by omega
end FractionalDimension.HalfLevelKernel
