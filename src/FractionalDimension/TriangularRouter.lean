import FractionalDimension.CarrierQuotient

/-!
# Triangular prefix permutations and the original face router

The router uses the manuscript's per-digit choice between g, Sg, Tg and STg.
Its bijectivity is proved by recovery of successive input digits. No router
bijectivity, congestion, or geometric fiber premise is assumed.
-/

namespace FractionalDimension.CarrierRouter

open CarrierGeometry

def PrefixEq {b m : ℕ} (x y : DigitWord b m) (k : ℕ) : Prop :=
  ∀ i : Fin m, i.val < k → x i = y i

structure PrefixPermutation (b m : ℕ) where
  perm : DigitWord b m ≃ DigitWord b m
  forward : ∀ k x y, PrefixEq x y k → PrefixEq (perm x) (perm y) k
  backward : ∀ k x y, PrefixEq x y k → PrefixEq (perm.symm x) (perm.symm y) k

noncomputable def PrefixPermutation.identity (b m : ℕ) : PrefixPermutation b m where
  perm := Equiv.refl _
  forward := fun _ _ _ h => h
  backward := fun _ _ _ h => h

/-- S.comp T is the original composite S(Tg). -/
noncomputable def PrefixPermutation.comp {b m : ℕ}
    (S T : PrefixPermutation b m) : PrefixPermutation b m where
  perm := T.perm.trans S.perm
  forward := fun k x y h => S.forward k _ _ (T.forward k x y h)
  backward := fun k x y h => T.backward k _ _ (S.backward k x y h)

noncomputable def hybrid {b m : ℕ} (P : Fin m → PrefixPermutation b m)
    (x : DigitWord b m) : DigitWord b m := fun i => (P i).perm x i

/-- Arbitrarily selecting one genuine triangular permutation at each digit
still gives an injective full-word map. -/
theorem hybrid_injective {b m : ℕ} (P : Fin m → PrefixPermutation b m) :
    Function.Injective (hybrid P) := by
  intro x y hxy
  have hprefix : ∀ k : ℕ, PrefixEq x y k := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i.val < k
      · exact ih i hik
      · have hiv : i.val = k := by omega
        have hout : PrefixEq ((P i).perm x) ((P i).perm y) (k+1) := by
          intro j hj
          by_cases hjk : j.val < k
          · exact (P i).forward k x y ih j hjk
          · have hji : j = i := by apply Fin.ext; omega
            subst j
            exact congrFun hxy i
        have hin := (P i).backward (k+1) ((P i).perm x) ((P i).perm y) hout
        simpa only [Equiv.symm_apply_apply] using hin i hi
  funext i
  exact hprefix m i i.isLt

noncomputable def hybridEquiv {b m : ℕ} (P : Fin m → PrefixPermutation b m) :
    DigitWord b m ≃ DigitWord b m :=
  Equiv.ofBijective (hybrid P)
    ⟨hybrid_injective P, Finite.surjective_of_injective (hybrid_injective P)⟩

noncomputable def routerChoice {b m : ℕ} (S T : PrefixPermutation b m)
    (h k : ℕ) (i : Fin m) : PrefixPermutation b m :=
  if i.val < h then
    if i.val < k then S.comp T else S
  else if i.val < k then T else PrefixPermutation.identity b m

noncomputable def router {b m : ℕ} (S T : PrefixPermutation b m)
    (h k : ℕ) : DigitWord b m ≃ DigitWord b m :=
  hybridEquiv (routerChoice S T h k)

@[simp] theorem router_digit {b m : ℕ} (S T : PrefixPermutation b m)
    (h k : ℕ) (x : DigitWord b m) (i : Fin m) :
    router S T h k x i = if i.val < h then
      (if i.val < k then S.perm (T.perm x) i else S.perm x i)
      else if i.val < k then T.perm x i else x i := by
  classical
  change hybrid (routerChoice S T h k) x i = _
  simp only [hybrid, routerChoice]
  split_ifs <;> rfl

/-- Moving to the next horizontal stage changes only that licensed digit. -/
theorem router_succ_h_eq_away {b m : ℕ} (S T : PrefixPermutation b m)
    (h k : ℕ) (x : DigitWord b m) (i : Fin m) (hi : i.val ≠ h) :
    router S T (h+1) k x i = router S T h k x i := by
  have hh : (i.val < h+1) = (i.val < h) := propext (by omega)
  simp only [router_digit, hh]

/-- Moving to the next vertical stage changes only that licensed digit. -/
theorem router_succ_k_eq_away {b m : ℕ} (S T : PrefixPermutation b m)
    (h k : ℕ) (x : DigitWord b m) (i : Fin m) (hi : i.val ≠ k) :
    router S T h (k+1) x i = router S T h k x i := by
  have hk : (i.val < k+1) = (i.val < k) := propext (by omega)
  simp only [router_digit, hk]

@[simp] theorem router_zero_zero {b m : ℕ} (S T : PrefixPermutation b m) (x : DigitWord b m) :
    router S T 0 0 x = x := by
  funext i
  simp

@[simp] theorem router_full_zero {b m : ℕ} (S T : PrefixPermutation b m) (x : DigitWord b m) :
    router S T m 0 x = S.perm x := by
  funext i
  simp [i.isLt]

@[simp] theorem router_zero_full {b m : ℕ} (S T : PrefixPermutation b m) (x : DigitWord b m) :
    router S T 0 m x = T.perm x := by
  funext i
  simp [i.isLt]

/-- Top and bottom face boundaries agree on the same original T-translate. -/
theorem router_top_boundary {b m : ℕ} (S T : PrefixPermutation b m)
    (h : ℕ) (x : DigitWord b m) :
    router S T h m x = router S T h 0 (T.perm x) := by
  funext i
  simp [i.isLt]

/-- Right and left boundaries agree on the same original S-translate when
left and right actions commute. -/
theorem router_right_boundary {b m : ℕ} (S T : PrefixPermutation b m)
    (hcomm : Function.Commute S.perm T.perm) (k : ℕ) (x : DigitWord b m) :
    router S T m k x = router S T 0 k (S.perm x) := by
  funext i
  simp [i.isLt, hcomm x]

/-- The original sheet router is a bijection at every pair of stage counts. -/
noncomputable def sheetRouter {H : Type*} {b m : ℕ} (encode : H ≃ DigitWord b m)
    (S T : PrefixPermutation b m) (h k : ℕ) : H ≃ H :=
  encode.trans ((router S T h k).trans encode.symm)

/-- A horizontal router stage is a generating licensed-wall identification. -/
theorem sheetRouter_succ_h_licensed {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (S T : PrefixPermutation b js.length)
    (h k X Y : ℕ) (hh : h < js.length)
    (hgate : GateAt js ⟨h,hh⟩ X ∨ GateAt js ⟨h,hh⟩ Y) (g : H) :
    LicensedSheetStep encode X Y (sheetRouter encode S T h k g)
      (sheetRouter encode S T (h+1) k g) := by
  refine ⟨⟨h,hh⟩,hgate,?_⟩
  intro i hi
  have hiv : i.val ≠ h := fun hv => hi (Fin.ext hv)
  simpa only [sheetRouter, Equiv.trans_apply, Equiv.apply_symm_apply] using
    (router_succ_h_eq_away S T h k (encode g) i hiv).symm

end FractionalDimension.CarrierRouter

#print axioms FractionalDimension.CarrierRouter.hybrid_injective
#print axioms FractionalDimension.CarrierRouter.router_succ_h_eq_away
#print axioms FractionalDimension.CarrierRouter.router_top_boundary
#print axioms FractionalDimension.CarrierRouter.router_right_boundary
#print axioms FractionalDimension.CarrierRouter.sheetRouter_succ_h_licensed