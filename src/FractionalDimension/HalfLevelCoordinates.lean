import FractionalDimension.HalfLevelKernel

namespace FractionalDimension.HalfLevelCoordinates
open FractionalDimension.HalfLevelKernel

def integerCoordinate (l k : ℕ) : ℤ →+ J l k where
  toFun z := ⟨(3^l : ZMod (3^(l+k))) * (z : ZMod (3^(l+k))), by
    change reduction l k ((3^l : ZMod (3^(l+k))) * (z : ZMod (3^(l+k)))) = 0
    simp only [map_mul, map_pow, map_ofNat]
    have hz : (3 : ZMod (3^l))^l = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^l)
    rw [hz, zero_mul]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' z w := by apply Subtype.ext; simp [mul_add]

def coordinate (l k : ℕ) : ZMod (3^k) →+ J l k :=
  ZMod.lift (3^k) ⟨integerCoordinate l k, by
    apply Subtype.ext
    change (3^l : ZMod (3^(l+k))) * ((3^k : ℕ) : ℤ) = 0
    push_cast
    rw [← pow_add]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^(l+k))⟩

@[simp] theorem coordinate_intCast (l k : ℕ) (z : ℤ) :
    (coordinate l k (z : ZMod (3^k)) : ZMod (3^(l+k))) = 3^l * (z : ZMod (3^(l+k))) := by
  simp [coordinate, integerCoordinate]

@[simp] theorem coordinate_natCast (l k m : ℕ) :
    (coordinate l k (m : ZMod (3^k)) : ZMod (3^(l+k))) = 3^l * (m : ZMod (3^(l+k))) := by
  exact_mod_cast coordinate_intCast l k (m : ℤ)

theorem coordinate_surjective (l k : ℕ) : Function.Surjective (coordinate l k) := by
  intro x
  obtain ⟨t,ht⟩ := val_divisible l k x
  refine ⟨(t : ZMod (3^k)), ?_⟩
  apply Subtype.ext
  rw [coordinate_natCast]
  calc
    (3^l : ZMod (3^(l+k))) * (t : ZMod (3^(l+k))) = (x.val.val : ZMod (3^(l+k))) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg (fun m : ℕ => (m : ZMod (3^(l+k)))) ht.symm
    _ = _ := ZMod.natCast_zmod_val x.val

/-- The coefficient identification is proved, rather than assumed as kernel data. -/
noncomputable def coordinateEquiv (l k : ℕ) : ZMod (3^k) ≃+ J l k := by
  classical
  letI : Fintype (J l k) := Fintype.ofFinite _
  apply AddEquiv.ofBijective (coordinate l k)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨coordinate_surjective l k, ?_⟩
  simp only [← Nat.card_eq_fintype_card, Nat.card_zmod, card_J]

/-- The actual group equivalence with three coefficients over ZMod(3^k). -/
noncomputable def kernelEquiv (l k : ℕ) (hkl : k ≤ l) :
    Multiplicative (ZMod (3^k) × ZMod (3^k) × ZMod (3^k)) ≃* K l k :=
  (AddEquiv.toMultiplicative ((coordinateEquiv l k).prodCongr
    ((coordinateEquiv l k).prodCongr (coordinateEquiv l k)))).trans
      (HalfLevelKernel.kernelEquiv l k hkl)
@[simp] theorem coordinateEquiv_apply (l k : ℕ) (x : ZMod (3^k)) :
    coordinateEquiv l k x = coordinate l k x := rfl

theorem coordinate_value (l k : ℕ) (x : ZMod (3^k)) :
    (coordinate l k x : ZMod (3^(l+k))) = 3^l * (x.val : ZMod (3^(l+k))) := by
  have hx := coordinate_natCast l k x.val
  rw [ZMod.natCast_zmod_val] at hx
  exact hx

/-- The equivalence really is X ↦ I+3^l X, using canonical representatives only to write entries. -/
theorem kernelEquiv_matrix (l k : ℕ) (hkl : k ≤ l) (a b c : ZMod (3^k)) :
    (((kernelEquiv l k hkl) (Multiplicative.ofAdd (a,b,c))).val :
      ConductorAlgebra.M₂ (ZMod (3^(l+k)))) =
    1 + (3^l : ZMod (3^(l+k))) •
      ConductorAlgebra.traceless (a.val : ZMod (3^(l+k)))
        (b.val : ZMod (3^(l+k))) (c.val : ZMod (3^(l+k))) := by
  have hcoord (x : ZMod (3^k)) :
      (coordinateEquiv l k x : ZMod (3^(l+k))) = 3^l * (x.val : ZMod (3^(l+k))) :=
    coordinate_value l k x
  change (!![1+(coordinateEquiv l k a : ZMod (3^(l+k))), coordinateEquiv l k b;
    coordinateEquiv l k c, 1-(coordinateEquiv l k a : ZMod (3^(l+k)))] :
      ConductorAlgebra.M₂ (ZMod (3^(l+k)))) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ConductorAlgebra.traceless, coordinate_value] <;> ring
end FractionalDimension.HalfLevelCoordinates
