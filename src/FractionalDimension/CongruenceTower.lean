import FractionalDimension.PrimePowerSL2Count
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The actual prime-power SL2 principal congruence kernel tower

Level u is the kernel of SL2(ZMod(3^(u+1))) -> SL2(ZMod3). Reduction maps
preserve the genuine matrix group multiplication, rather than replacing group
labels by digitwise addition. No cardinality, expansion, or integer-surjectivity
claim is assumed. Integer congruence matrices map canonically into this tower;
identification with the full finite kernel requires a separate surjectivity proof.
-/

namespace FractionalDimension.CongruenceTower

abbrev modulus (u : ℕ) : ℕ := 3 ^ (u + 1)

instance modulus_neZero (u : ℕ) : NeZero (modulus u) :=
  ⟨pow_ne_zero _ (by decide)⟩

abbrev SL (u : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus u))

def ringReduction {u v : ℕ} (hvu : v ≤ u) :
    ZMod (modulus u) →+* ZMod (modulus v) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right hvu 1)) (ZMod (modulus v))

@[simp] theorem ringReduction_refl (u : ℕ) :
    ringReduction (Nat.le_refl u) = RingHom.id (ZMod (modulus u)) :=
  Subsingleton.elim _ _

theorem ringReduction_comp {u v w : ℕ} (hwv : w ≤ v) (hvu : v ≤ u) :
    (ringReduction hwv).comp (ringReduction hvu) = ringReduction (hwv.trans hvu) :=
  Subsingleton.elim _ _

/-- Matrix-entry reduction is an actual group homomorphism. -/
def slReduction {u v : ℕ} (hvu : v ≤ u) : SL u →* SL v :=
  Matrix.SpecialLinearGroup.map (ringReduction hvu)

@[simp] theorem slReduction_apply {u v : ℕ} (hvu : v ≤ u) (A : SL u) (i j : Fin 2) :
    slReduction hvu A i j = ringReduction hvu (A i j) := rfl

@[simp] theorem slReduction_refl (u : ℕ) :
    slReduction (Nat.le_refl u) = MonoidHom.id (SL u) := by
  ext A i j
  change ringReduction (Nat.le_refl u) (A i j) = A i j
  rw [ringReduction_refl, RingHom.id_apply]

theorem slReduction_comp_apply {u v w : ℕ}
    (hwv : w ≤ v) (hvu : v ≤ u) (A : SL u) :
    slReduction hwv (slReduction hvu A) = slReduction (hwv.trans hvu) A := by
  ext i j
  change ((ringReduction hwv).comp (ringReduction hvu)) (A i j) = _
  rw [ringReduction_comp]
  rfl

/-- These are genuine principal congruence subgroups of the finite SL2 groups. -/
def principalKernel (u : ℕ) : Subgroup (SL u) :=
  (slReduction (Nat.zero_le u)).ker

abbrev Level (u : ℕ) := principalKernel u

instance levelFinite (u : ℕ) : Finite (Level u) := inferInstance

noncomputable instance levelFintype (u : ℕ) : Fintype (Level u) := Fintype.ofFinite _

instance principalKernel_normal (u : ℕ) : (principalKernel u).Normal :=
  (slReduction (Nat.zero_le u)).normal_ker

@[simp] theorem mem_principalKernel (u : ℕ) (A : SL u) :
    A ∈ principalKernel u ↔ slReduction (Nat.zero_le u) A = 1 := Iff.rfl

/-- Reduction retains the exact nonabelian group law. -/
def reduce {u v : ℕ} (hvu : v ≤ u) : Level u →* Level v where
  toFun A := ⟨slReduction hvu A, by
    change slReduction (Nat.zero_le v) (slReduction hvu A) = 1
    rw [slReduction_comp_apply]
    exact A.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext ((slReduction hvu).map_mul (A : SL u) (B : SL u))

@[simp] theorem reduce_val {u v : ℕ} (hvu : v ≤ u) (A : Level u) :
    (reduce hvu A : SL v) = slReduction hvu A := rfl

@[simp] theorem reduce_refl (u : ℕ) (A : Level u) :
    reduce (Nat.le_refl u) A = A := by
  apply Subtype.ext
  change slReduction (Nat.le_refl u) A = A
  rw [slReduction_refl, MonoidHom.id_apply]

theorem reduce_comp {u v w : ℕ} (hwv : w ≤ v) (hvu : v ≤ u) (A : Level u) :
    reduce hwv (reduce hvu A) = reduce (hwv.trans hvu) A :=
  Subtype.ext (slReduction_comp_apply hwv hvu A)

theorem reduce_mul {u v : ℕ} (hvu : v ≤ u) (A B : Level u) :
    reduce hvu (A * B) = reduce hvu A * reduce hvu B := (reduce hvu).map_mul A B

theorem reduce_inv {u v : ℕ} (hvu : v ≤ u) (A : Level u) :
    reduce hvu A⁻¹ = (reduce hvu A)⁻¹ := (reduce hvu).map_inv A

instance reduce_kernel_normal {u v : ℕ} (hvu : v ≤ u) : (reduce hvu).ker.Normal :=
  (reduce hvu).normal_ker

/-- Level zero is the trivial group, as in H_0={1}. -/
instance levelZero_subsingleton : Subsingleton (Level 0) := by
  constructor
  intro A B
  apply Subtype.ext
  have hA : (A : SL 0) = 1 := by
    have h := A.property
    change slReduction (Nat.le_refl 0) A = 1 at h
    simpa only [slReduction_refl, MonoidHom.id_apply] using h
  have hB : (B : SL 0) = 1 := by
    have h := B.property
    change slReduction (Nat.le_refl 0) B = 1 at h
    simpa only [slReduction_refl, MonoidHom.id_apply] using h
  exact hA.trans hB.symm

/-- The manuscript's positive integer ell samples every ell-th tower level. -/
abbrev H (ell m : ℕ) := Level (ell * m)

def prefixReduction {ell m k : ℕ} (hkm : k ≤ m) : H ell m →* H ell k :=
  reduce (Nat.mul_le_mul_left ell hkm)

theorem prefixReduction_comp {ell m k j : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) (A : H ell m) :
    prefixReduction hjk (prefixReduction hkm A) = prefixReduction (hjk.trans hkm) A :=
  reduce_comp _ _ A

def integerReduction (u : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* SL u :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (modulus u)))

theorem integerReduction_compat {u v : ℕ} (hvu : v ≤ u)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    slReduction hvu (integerReduction u A) = integerReduction v A := by
  have h : (ringReduction hvu).comp (Int.castRingHom (ZMod (modulus u))) =
      Int.castRingHom (ZMod (modulus v)) := Subsingleton.elim _ _
  ext i j
  change ((ringReduction hvu).comp (Int.castRingHom (ZMod (modulus u)))) (A i j) = _
  rw [h]
  rfl

/-- Exactly the matrices in Gamma(3), not an abstract replacement group. -/
def GammaThree : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (integerReduction 0).ker

/-- Canonical reduction of Gamma(3) into each actual finite kernel. -/
def fromGammaThree (u : ℕ) : GammaThree →* Level u where
  toFun A := ⟨integerReduction u A, by
    change slReduction (Nat.zero_le u) (integerReduction u A) = 1
    rw [integerReduction_compat]
    exact A.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext ((integerReduction u).map_mul (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (B : Matrix.SpecialLinearGroup (Fin 2) ℤ))

theorem fromGammaThree_compat {u v : ℕ} (hvu : v ≤ u) (A : GammaThree) :
    reduce hvu (fromGammaThree u A) = fromGammaThree v A :=
  Subtype.ext (integerReduction_compat hvu A)


/-- The separately proved Gauss-coordinate count applies to this exact kernel. -/
theorem card_Level (u : ℕ) : Nat.card (Level u) = 3 ^ (3 * u) :=
  PrimePowerSL2Count.card_H u

/-- A principal-kernel matrix is uniquely determined by its first three entries. -/
theorem level_ext_three {u : ℕ} (A B : Level u)
    (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1)
    (h10 : A.1 1 0 = B.1 1 0) : A = B := by
  apply (PrimePowerSL2Count.kernelEquiv u).injective
  apply Prod.ext
  · exact Subtype.ext h00
  · apply Prod.ext
    · exact Subtype.ext h01
    · exact Subtype.ext h10

/-- Every genuine lower-level matrix has a genuine higher-level lift. -/
theorem reduce_surjective {u v : ℕ} (hvu : v ≤ u) :
    Function.Surjective (reduce hvu) := by
  intro low
  have hlow := (PrimePowerSL2Count.mem_H_iff v low.1).mp low.2
  have hlift : Function.Surjective (ringReduction hvu) :=
    ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.add_le_add_right hvu 1))
  obtain ⟨a, ha⟩ := hlift (low.1 0 0)
  obtain ⟨b, hb⟩ := hlift (low.1 0 1)
  obtain ⟨c, hc⟩ := hlift (low.1 1 0)
  have hresidue (x : ZMod (modulus u)) (y : ZMod (modulus v))
      (hxy : ringReduction hvu x = y) :
      PrimePowerSL2Count.reduction u x = PrimePowerSL2Count.reduction v y := by
    change ringReduction (Nat.zero_le u) x = ringReduction (Nat.zero_le v) y
    calc
      _ = ringReduction (Nat.zero_le v) (ringReduction hvu x) :=
        (congrArg (fun f => f x) (ringReduction_comp (Nat.zero_le v) hvu)).symm
      _ = _ := congrArg (ringReduction (Nat.zero_le v)) hxy
  let high : Level u := PrimePowerSL2Count.fromParameters u
    (⟨a, (hresidue a _ ha).trans hlow.1⟩,
      ⟨b, (hresidue b _ hb).trans hlow.2.1⟩,
      ⟨c, (hresidue c _ hc).trans hlow.2.2.1⟩)
  refine ⟨high, ?_⟩
  apply level_ext_three
  · exact ha
  · exact hb
  · exact hc

/-- The exact relative kernel cardinality, with no abelian replacement. -/
theorem card_reduce_kernel {u v : ℕ} (hvu : v ≤ u) :
    Nat.card (reduce hvu).ker = 3 ^ (3 * (u - v)) := by
  have hr : (reduce hvu).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (reduce_surjective hvu)
  have hcard := (reduce hvu).ker.card_mul_index
  rw [Subgroup.index_ker, hr] at hcard
  rw [Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (Level v)) ≃* Level v).toEquiv,
    card_Level, card_Level] at hcard
  have hp : 3 ^ (3 * u) = 3 ^ (3 * (u - v)) * 3 ^ (3 * v) := by
    rw [<- pow_add]
    congr 1
    omega
  rw [hp] at hcard
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ (3 * v)) hcard

/-- Exactly |H_m|=b^m for b=3^(3*ell), not merely an asymptotic count. -/
theorem card_H (ell m : ℕ) : Nat.card (H ell m) = (3 ^ (3 * ell)) ^ m := by
  rw [card_Level, <- pow_mul]
  congr 1
  exact (Nat.mul_assoc 3 ell m).symm

/-- Every sampled prefix projection is onto. -/
theorem prefixReduction_surjective {ell m k : ℕ} (hkm : k ≤ m) :
    Function.Surjective (prefixReduction (ell := ell) hkm) := reduce_surjective _

/-- Each consecutive sampled reduction has exactly b elements in its kernel. -/
theorem card_prefixReduction_kernel (ell m : ℕ) :
    Nat.card (prefixReduction (ell := ell) (Nat.le_succ m)).ker = 3 ^ (3 * ell) := by
  change Nat.card (reduce (Nat.mul_le_mul_left ell (Nat.le_succ m))).ker = _
  rw [card_reduce_kernel]
  simp only [Nat.mul_succ, Nat.add_sub_cancel_left]
end FractionalDimension.CongruenceTower
