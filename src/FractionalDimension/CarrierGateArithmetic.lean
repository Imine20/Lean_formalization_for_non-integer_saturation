import FractionalDimension.Covering

namespace FractionalDimension.CarrierGateArithmetic

/-- Every cell is within two fine spacings of a genuine interior wall of
exactly the specified arithmetic gate order. -/
theorem nearest_gate (q j L x : ℕ) (hq : 0 < q) (hj : 3 ≤ j)
    (hdiv : j * q ∣ L) (hx : x < L) :
    ∃ t : ℕ, 0 < t ∧ t < L ∧ q ∣ t ∧ ¬ j * q ∣ t ∧
      x - (t - 1) + (t - 1 - x) ≤ 2 * q := by
  obtain ⟨h, hL⟩ := hdiv
  let k := x / q
  let K := j * h
  have hLeq : L = K * q := by rw [hL]; dsimp [K]; ring
  have hkK : k < K := (Nat.div_lt_iff_lt_mul hq).2 (by simpa only [hLeq] using hx)
  have hxlow : k * q ≤ x := Nat.div_mul_le_self x q
  have hxup : x < k * q + q := by
    have hh := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (x / q))
    simpa only [k, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using hh
  by_cases hjk : j ∣ k
  · obtain ⟨a, ha⟩ := hjk
    have hab : a < h := (Nat.mul_lt_mul_left (by omega : 0 < j)).mp (by
      simpa only [ha, K] using hkK)
    have hmul : j * (a + 1) ≤ j * h := Nat.mul_le_mul_left j (Nat.succ_le_of_lt hab)
    have hstep : k + 1 < K := by dsimp [K]; nlinarith only [ha, hmul, hj]
    let t := (k + 1) * q
    have htpos : 0 < t := Nat.mul_pos (Nat.succ_pos k) hq
    have htL : t < L := by rw [hLeq]; exact Nat.mul_lt_mul_of_pos_right hstep hq
    have hnot : ¬ j ∣ k + 1 := by
      intro hd
      have hdiff : j ∣ (k + 1) - k := Nat.dvd_sub hd ⟨a, ha⟩
      have hone : j ∣ 1 := by simpa using hdiff
      have hjone := Nat.le_of_dvd (by norm_num : 0 < 1) hone
      omega
    refine ⟨t, htpos, htL, ⟨k + 1, by dsimp [t]; ring⟩, ?_, ?_⟩
    · intro hd
      exact hnot ((Nat.mul_dvd_mul_iff_right hq).mp hd)
    · dsimp [t]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
  · have hkpos : 0 < k := Nat.pos_of_ne_zero (by
      intro hkzero
      apply hjk
      simpa only [hkzero] using dvd_zero j)
    let t := k * q
    have htpos : 0 < t := Nat.mul_pos hkpos hq
    have htL : t < L := hxlow.trans_lt hx
    refine ⟨t, htpos, htL, ⟨k, by dsimp [t]; ring⟩, ?_, ?_⟩
    · intro hd
      exact hjk ((Nat.mul_dvd_mul_iff_right hq).mp hd)
    · dsimp [t]
      omega

end FractionalDimension.CarrierGateArithmetic