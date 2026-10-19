import FractionalDimension.TriangularRouter
import FractionalDimension.IntegralCarrierCover

/-!
# The triangular router for the genuine original congruence quotient

Normal congruence reduction proves that left and right group translations
preserve each digit prefix. Their inverses do also. Thus the original router
has no assumed triangularity or commuting-action premise.
-/

namespace FractionalDimension.CarrierRouter

open CarrierGeometry CanonicalCongruenceQuotient

/-- Equality of coarse digits is exactly equality in the original quotient
reduction. -/
theorem integral_prefix_eq_iff (ell m k : ℕ) (hk : k ≤ m)
    (g h : GammaQuotient (ell*m)) :
    PrefixEq (integralPrefixEncoding ell m g) (integralPrefixEncoding ell m h) k ↔
      quotientReduce (Nat.mul_le_mul_left ell hk) g =
        quotientReduce (Nat.mul_le_mul_left ell hk) h := by
  constructor
  · intro hp
    apply (integralPrefixEncoding ell k).injective
    funext i
    rw [← integralPrefixEncoding_prefix ell m k hk g i,
      ← integralPrefixEncoding_prefix ell m k hk h i]
    exact hp (Fin.castLE hk i) i.isLt
  · intro hred i hi
    let j : Fin k := ⟨i.val,hi⟩
    have hcast : Fin.castLE hk j = i := by apply Fin.ext; rfl
    have heq := congrArg (fun A => integralPrefixEncoding ell k A j) hred
    dsimp only at heq
    rw [← integralPrefixEncoding_prefix ell m k hk g j,
      ← integralPrefixEncoding_prefix ell m k hk h j] at heq
    simpa only [hcast] using heq

/-- Genuine left translations preserve every original congruence prefix. -/
theorem integral_left_preserves_prefix (ell m : ℕ) (a g h : GammaQuotient (ell*m))
    (k : ℕ) (hp : PrefixEq (integralPrefixEncoding ell m g) (integralPrefixEncoding ell m h) k) :
    PrefixEq (integralPrefixEncoding ell m (a*g)) (integralPrefixEncoding ell m (a*h)) k := by
  by_cases hk : k ≤ m
  · apply (integral_prefix_eq_iff ell m k hk _ _).mpr
    have heq := (integral_prefix_eq_iff ell m k hk g h).mp hp
    simp only [map_mul, heq]
  · have heq : g = h := by
      apply (integralPrefixEncoding ell m).injective
      funext i
      apply hp i
      have hi := i.isLt
      omega
    subst h
    intro i hi
    rfl

/-- Genuine right translations preserve every original congruence prefix. -/
theorem integral_right_preserves_prefix (ell m : ℕ) (a g h : GammaQuotient (ell*m))
    (k : ℕ) (hp : PrefixEq (integralPrefixEncoding ell m g) (integralPrefixEncoding ell m h) k) :
    PrefixEq (integralPrefixEncoding ell m (g*a)) (integralPrefixEncoding ell m (h*a)) k := by
  by_cases hk : k ≤ m
  · apply (integral_prefix_eq_iff ell m k hk _ _).mpr
    have heq := (integral_prefix_eq_iff ell m k hk g h).mp hp
    simp only [map_mul, heq]
  · have heq : g = h := by
      apply (integralPrefixEncoding ell m).injective
      funext i
      apply hp i
      have hi := i.isLt
      omega
    subst h
    intro i hi
    rfl

noncomputable def integralLeftPermutation (ell m : ℕ) (a : GammaQuotient (ell*m)) :
    PrefixPermutation (CongruenceDigits.branching ell) m where
  perm := (integralPrefixEncoding ell m).symm.trans
    ((Equiv.mulLeft a).trans (integralPrefixEncoding ell m))
  forward := by
    intro k x y hp
    change PrefixEq
      (integralPrefixEncoding ell m (a*(integralPrefixEncoding ell m).symm x))
      (integralPrefixEncoding ell m (a*(integralPrefixEncoding ell m).symm y)) k
    apply integral_left_preserves_prefix
    simpa only [Equiv.apply_symm_apply] using hp
  backward := by
    intro k x y hp
    change PrefixEq
      (integralPrefixEncoding ell m (a⁻¹*(integralPrefixEncoding ell m).symm x))
      (integralPrefixEncoding ell m (a⁻¹*(integralPrefixEncoding ell m).symm y)) k
    apply integral_left_preserves_prefix
    simpa only [Equiv.apply_symm_apply] using hp

noncomputable def integralRightPermutation (ell m : ℕ) (a : GammaQuotient (ell*m)) :
    PrefixPermutation (CongruenceDigits.branching ell) m where
  perm := (integralPrefixEncoding ell m).symm.trans
    ((Equiv.mulRight a).trans (integralPrefixEncoding ell m))
  forward := by
    intro k x y hp
    change PrefixEq
      (integralPrefixEncoding ell m ((integralPrefixEncoding ell m).symm x*a))
      (integralPrefixEncoding ell m ((integralPrefixEncoding ell m).symm y*a)) k
    apply integral_right_preserves_prefix
    simpa only [Equiv.apply_symm_apply] using hp
  backward := by
    intro k x y hp
    change PrefixEq
      (integralPrefixEncoding ell m ((integralPrefixEncoding ell m).symm x*a⁻¹))
      (integralPrefixEncoding ell m ((integralPrefixEncoding ell m).symm y*a⁻¹)) k
    apply integral_right_preserves_prefix
    simpa only [Equiv.apply_symm_apply] using hp

/-- Actual left and right translations commute by associativity in the
original nonabelian group. No abelianization is used. -/
theorem integral_translations_commute (ell m : ℕ) (a c : GammaQuotient (ell*m)) :
    Function.Commute (integralLeftPermutation ell m a).perm
      (integralRightPermutation ell m c).perm := by
  intro x
  simp only [integralLeftPermutation, integralRightPermutation, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  change integralPrefixEncoding ell m (a*((integralPrefixEncoding ell m).symm x*c)) =
    integralPrefixEncoding ell m ((a*(integralPrefixEncoding ell m).symm x)*c)
  rw [mul_assoc]

/-- The exact original left-right face router, at each pair of stage counts. -/
noncomputable def integralSheetRouter (ell m : ℕ) (a c : GammaQuotient (ell*m))
    (h k : ℕ) : GammaQuotient (ell*m) ≃ GammaQuotient (ell*m) :=
  sheetRouter (integralPrefixEncoding ell m)
    (integralLeftPermutation ell m a) (integralRightPermutation ell m c) h k

end FractionalDimension.CarrierRouter

#print axioms FractionalDimension.CarrierRouter.integral_prefix_eq_iff
#print axioms FractionalDimension.CarrierRouter.integral_left_preserves_prefix
#print axioms FractionalDimension.CarrierRouter.integral_right_preserves_prefix
#print axioms FractionalDimension.CarrierRouter.integral_translations_commute