import Mathlib.Tactic

namespace FractionalDimension.CarrierGateArithmetic

/-- A short coordinate interval meets only a bounded quotient window, even
when its left endpoint is truncated at zero. No divisibility is needed here. -/
theorem quotient_window_bounds (q R A x t : ℕ) (hq : 0<q)
    (hR : R≤A*q) (hleft : x≤t+R) (hright : t≤x+R+1) :
    x/q≤t/q+A ∧ t/q≤x/q+A+1 := by
  constructor
  · have hxt : x≤t+A*q := by omega
    have hd := Nat.div_le_div_right hxt (c := q)
    simpa only [Nat.add_mul_div_right _ _ hq] using hd
  · have htx : t≤x+(A+1)*q := by
      have hq1 : 1≤q := hq
      rw [Nat.add_mul]
      omega
    have hd := Nat.div_le_div_right htx (c := q)
    simpa only [Nat.add_mul_div_right _ _ hq, Nat.add_assoc] using hd

theorem quotient_mem_window (q R A x t : ℕ) (hq : 0<q)
    (hR : R≤A*q) (hleft : x≤t+R) (hright : t≤x+R+1) :
    t/q ∈ Finset.Icc (x/q-A) (x/q+A+1) := by
  obtain ⟨h1,h2⟩ := quotient_window_bounds q R A x t hq hR hleft hright
  exact Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h1,h2⟩

theorem quotient_window_card (A x q : ℕ) :
    (Finset.Icc (x/q-A) (x/q+A+1)).card ≤ 2*A+2 := by
  rw [Nat.card_Icc]
  omega

end FractionalDimension.CarrierGateArithmetic