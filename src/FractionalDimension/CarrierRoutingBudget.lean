import FractionalDimension.CarrierGeometry

namespace FractionalDimension.CarrierGateArithmetic

/-- Sum of the genuine fine spacings at which successive digit changes occur. -/
noncomputable def suffixBudget : List ℕ → ℕ
  | [] => 0
  | _ :: js => js.prod + suffixBudget js

theorem suffixBudget_bound (js : List ℕ) (hjs : ∀ j ∈ js, 3 ≤ j) :
    2 * suffixBudget js + 1 ≤ js.prod := by
  induction js with
  | nil => simp [suffixBudget]
  | cons j js ih =>
    have hj : 3 ≤ j := hjs j (by simp)
    have htail : ∀ k ∈ js, 3 ≤ k := fun k hk => hjs k (by simp [hk])
    have hb := ih htail
    have hmul := Nat.mul_le_mul_right js.prod hj
    simp only [suffixBudget, List.prod_cons]
    omega

theorem routingCost_bound (js : List ℕ) (hjs : ∀ j ∈ js, 3 ≤ j) :
    5 * suffixBudget js ≤ 3 * js.prod := by
  have h := suffixBudget_bound js hjs
  omega

theorem suffixBudget_eq_sum (js : List ℕ) :
    suffixBudget js = ∑ i ∈ Finset.range js.length,
      CarrierGeometry.suffixScale js (i + 1) := by
  induction js with
  | nil => simp [suffixBudget]
  | cons j js ih =>
    simp only [suffixBudget, List.length_cons, Finset.sum_range_succ',
      CarrierGeometry.suffixScale, List.drop_succ_cons, List.drop_zero]
    simpa only [CarrierGeometry.suffixScale, Nat.add_assoc, add_comm] using
      congrArg (fun n => js.prod + n) ih

end FractionalDimension.CarrierGateArithmetic