import FractionalDimension.HalfLevelKernel

namespace FractionalDimension.ConicRoots
open FractionalDimension.HalfLevelKernel

def modThree (k : ℕ) : ZMod (3^(k+1)) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _

/-- Reduction modulo three detects units at every positive 3-power level. -/
theorem unit_iff_reduction (k : ℕ) (x : ZMod (3^(k+1))) :
    IsUnit x ↔ modThree k x ≠ 0 := by
  have he : modThree k x = (x.val : ZMod 3) := by
    calc
      modThree k x = modThree k (x.val : ZMod (3^(k+1))) :=
        congrArg (modThree k) (ZMod.natCast_zmod_val x).symm
      _ = _ := map_natCast _ _
  rw [he]
  change IsUnit x ↔ ¬ ((x.val : ZMod 3) = 0)
  rw [ZMod.natCast_eq_zero_iff]
  have hu := ZMod.isUnit_iff_coprime x.val (3^(k+1))
  rw [ZMod.natCast_zmod_val] at hu
  rw [hu]
  constructor
  · intro hc hd
    exact Nat.Prime.not_dvd_one Nat.prime_three
      (dvd_trans (Nat.dvd_gcd hd (dvd_pow_self 3 (by omega : k+1 ≠ 0)))
        (by rw [hc.gcd_eq_one]))
  · intro hn
    exact (Nat.coprime_comm.mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr hn)).pow_right _

theorem unit_two (k : ℕ) : IsUnit (2 : ZMod (3^k)) := by
  exact (ZMod.isUnit_iff_coprime 2 (3^k)).mpr
    ((by decide : Nat.Coprime 2 3).pow_right k)

/-- A unit square has exactly the two possible square roots, including at p=3. -/
theorem unit_square_roots (k : ℕ) (x y : ZMod (3^(k+1)))
    (hy : IsUnit y) (he : x^2 = y^2) : x = y ∨ x = -y := by
  have hy0 : modThree k y ≠ 0 := (unit_iff_reduction k y).mp hy
  have hu : IsUnit (x-y) ∨ IsUnit (x+y) := by
    by_cases hm : modThree k (x-y) = 0
    · right
      apply (unit_iff_reduction k (x+y)).mpr
      intro hp
      have hm' : modThree k x - modThree k y = 0 := by simpa using hm
      have hp' : modThree k x + modThree k y = 0 := by simpa using hp
      have hz : (2 : ZMod 3) * modThree k y = 0 := by linear_combination hp' - hm'
      exact hy0 ((mul_eq_zero.mp hz).resolve_left (by decide))
    · exact Or.inl ((unit_iff_reduction k (x-y)).mpr hm)
  have hz : (x-y)*(x+y) = 0 := by linear_combination he
  rcases hu with hm | hp
  · right
    have := hm.mul_left_cancel (show (x-y)*(x+y) = (x-y)*0 by simpa using hz)
    exact eq_neg_of_add_eq_zero_left this
  · left
    have := hp.mul_right_cancel (show (x-y)*(x+y) = 0*(x+y) by simpa using hz)
    exact sub_eq_zero.mp this

/-- Every conic solution has a unit derivative coordinate, including nilpotent determinant. -/
theorem conic_unit_coordinate (k : ℕ) (d a b : ZMod (3^(k+1)))
    (he : a^2 + d*b^2 = 1) : IsUnit a ∨ (IsUnit d ∧ IsUnit b) := by
  by_cases ha : IsUnit a
  · exact Or.inl ha
  · right
    have ha0 : modThree k a = 0 := by
      by_contra hn
      exact ha ((unit_iff_reduction k a).mpr hn)
    have hf := congrArg (modThree k) he
    simp only [map_add, map_pow, map_mul, map_one, ha0, zero_pow (by decide : 2 ≠ 0), zero_add] at hf
    have hd : modThree k d ≠ 0 := by intro hz; simp [hz] at hf
    have hb : modThree k b ≠ 0 := by intro hz; simp [hz] at hf
    exact ⟨(unit_iff_reduction k d).mpr hd, (unit_iff_reduction k b).mpr hb⟩
end FractionalDimension.ConicRoots

namespace FractionalDimension.ConicRoots
open scoped BigOperators

private theorem card_le_two {R : Type*} [Fintype R] [Neg R] (P : R → Prop) [DecidablePred P]
    (h : ∀ x y, P x → P y → x = y ∨ x = -y) :
    Fintype.card {x // P x} ≤ 2 := by
  classical
  rw [Fintype.card_subtype]
  by_cases hn : (Finset.univ.filter P).Nonempty
  · obtain ⟨y, hy⟩ := hn
    have hyP : P y := (Finset.mem_filter.mp hy).2
    calc
      (Finset.univ.filter P).card ≤ ({y,-y} : Finset R).card := by
        apply Finset.card_le_card
        intro x hx
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          h x y (Finset.mem_filter.mp hx).2 hyP
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- No Hensel certificate: the two-root bound is derived from unit cancellation. -/
theorem card_conic_unit_a (k : ℕ) (d : ZMod (3^(k+1))) :
    Fintype.card {p : ZMod (3^(k+1)) × ZMod (3^(k+1)) //
      p.2^2 + d*p.1^2 = 1 ∧ IsUnit p.2} ≤ 2 * 3^(k+1) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun b a : ZMod (3^(k+1)) => a^2+d*b^2=1 ∧ IsUnit a)), Fintype.card_sigma]
  calc
    _ ≤ ∑ _b : ZMod (3^(k+1)), 2 := by
      apply Finset.sum_le_sum
      intro b _
      apply card_le_two
      intro x y hx hy
      apply unit_square_roots k x y hy.2
      linear_combination hx.1 - hy.1
    _ = 2 * 3^(k+1) := by simp [ZMod.card, Nat.mul_comm]

/-- The second chart also has two roots per first coordinate; d is forced to be a unit. -/
theorem card_conic_unit_b (k : ℕ) (d : ZMod (3^(k+1))) :
    Fintype.card {p : ZMod (3^(k+1)) × ZMod (3^(k+1)) //
      p.1^2 + d*p.2^2 = 1 ∧ (IsUnit d ∧ IsUnit p.2)} ≤ 2 * 3^(k+1) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun a b : ZMod (3^(k+1)) => a^2+d*b^2=1 ∧ (IsUnit d ∧ IsUnit b))),
    Fintype.card_sigma]
  calc
    _ ≤ ∑ _a : ZMod (3^(k+1)), 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply card_le_two
      intro x y hx hy
      apply unit_square_roots k x y hy.2.2
      apply hy.2.1.mul_left_cancel
      linear_combination hx.1 - hy.1
    _ = 2 * 3^(k+1) := by simp [ZMod.card, Nat.mul_comm]

/-- Uniform count, valid for all determinants, including the nilpotent case. -/
theorem card_conic (k : ℕ) (d : ZMod (3^(k+1))) :
    Fintype.card {p : ZMod (3^(k+1)) × ZMod (3^(k+1)) //
      p.1^2 + d*p.2^2 = 1} ≤ 4 * 3^(k+1) := by
  classical
  let C := {p : ZMod (3^(k+1)) × ZMod (3^(k+1)) // p.1^2+d*p.2^2=1}
  let A := {p : ZMod (3^(k+1)) × ZMod (3^(k+1)) // p.2^2+d*p.1^2=1 ∧ IsUnit p.2}
  let B := {p : ZMod (3^(k+1)) × ZMod (3^(k+1)) // p.1^2+d*p.2^2=1 ∧ (IsUnit d ∧ IsUnit p.2)}
  let e : C → A ⊕ B := fun p =>
    if ha : IsUnit p.1.1 then Sum.inl ⟨(p.1.2,p.1.1), p.2, ha⟩
    else Sum.inr ⟨p.1, p.2, (conic_unit_coordinate k d p.1.1 p.1.2 p.2).resolve_left ha⟩
  have hi : Function.Injective e := by
    intro p q he
    by_cases hp : IsUnit p.1.1 <;> by_cases hq : IsUnit q.1.1
    · simp only [e, dif_pos hp, dif_pos hq] at he
      have hv := congrArg (fun t : A => t.1) (Sum.inl.inj he)
      apply Subtype.ext
      exact Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)
    · simp only [e, dif_pos hp, dif_neg hq] at he
      cases he
    · simp only [e, dif_neg hp, dif_pos hq] at he
      cases he
    · simp only [e, dif_neg hp, dif_neg hq] at he
      have hv := Sum.inr.inj he
      have hv' := congrArg (fun t : B => t.1) hv
      exact Subtype.ext hv'
  have hc := Fintype.card_le_of_injective e hi
  rw [Fintype.card_sum] at hc
  have ha := card_conic_unit_a k d
  have hb := card_conic_unit_b k d
  change Fintype.card C ≤ _
  change Fintype.card C ≤ Fintype.card A + Fintype.card B at hc
  change Fintype.card A ≤ _ at ha
  change Fintype.card B ≤ _ at hb
  omega
end FractionalDimension.ConicRoots
