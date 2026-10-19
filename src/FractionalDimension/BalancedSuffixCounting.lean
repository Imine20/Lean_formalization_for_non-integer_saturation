import FractionalDimension.SphereCutoff

namespace FractionalDimension.CarrierGeometry

theorem balancedRatios_take (lo hi : ℕ) (theta : ℝ) (m k : ℕ) (hk : k ≤ m) :
    (balancedRatios lo hi theta m).take k = balancedRatios lo hi theta k := by
  apply List.ext_getElem
  · simp [balancedRatios, min_eq_left hk]
  · intro i h1 h2
    simp [balancedRatios]

theorem balanced_suffix_eq_ratio (lo hi : ℕ) (theta : ℝ) (m k : ℕ)
    (hlo : 0 < lo) (hhi : 0 < hi) (hk : k ≤ m) :
    (suffixScale (balancedRatios lo hi theta m) k : ℝ) =
      (BalancedScales.scale lo hi theta m : ℝ) / BalancedScales.scale lo hi theta k := by
  have he : BalancedScales.scale lo hi theta m =
      BalancedScales.scale lo hi theta k * suffixScale (balancedRatios lo hi theta m) k := by
    rw [← balancedRatios_prod, ← balancedRatios_prod]
    have hh := congrArg List.prod (List.take_append_drop k (balancedRatios lo hi theta m))
    rw [List.prod_append, balancedRatios_take lo hi theta m k hk] at hh
    exact hh.symm
  have hpos : (0:ℝ) < BalancedScales.scale lo hi theta k := by
    exact_mod_cast BalancedScales.scale_pos hlo hhi theta k
  apply (eq_div_iff (ne_of_gt hpos)).mpr
  exact_mod_cast (by nlinarith [he] :
    suffixScale (balancedRatios lo hi theta m) k * BalancedScales.scale lo hi theta k =
      BalancedScales.scale lo hi theta m)

/-- The actual copied balanced suffix products, with a depth-independent
discrepancy factor. -/
theorem balanced_suffix_power_bounds (lo hi b : ℕ) (theta alpha : ℝ) (m k : ℕ)
    (hlo : 0 < lo) (hhi : 0 < hi) (horder : lo ≤ hi)
    (hzero : 0 ≤ theta) (hone : theta ≤ 1) (hk : k ≤ m)
    (halpha : 0 ≤ alpha) (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ)) :
    ((lo:ℝ)/hi)^alpha * (b:ℝ)^(m-k) ≤
      (suffixScale (balancedRatios lo hi theta m) k : ℝ)^alpha ∧
    (suffixScale (balancedRatios lo hi theta m) k : ℝ)^alpha ≤
      (1/((lo:ℝ)/hi))^alpha * (b:ℝ)^(m-k) := by
  have hc : (0:ℝ) < (lo:ℝ)/hi := div_pos (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hg := BalancedScales.growth_pos lo hi theta
  have hq : (0:ℝ) ≤ suffixScale (balancedRatios lo hi theta m) k := Nat.cast_nonneg _
  have hdiff : (m:ℝ)-(k:ℝ) = ((m-k:ℕ):ℝ) := (Nat.cast_sub hk).symm
  have hpow : (BalancedScales.growth lo hi theta ^ ((m:ℝ)-(k:ℝ))) ^ alpha = (b:ℝ)^(m-k) := by
    rw [hdiff, Real.rpow_natCast, ← Real.rpow_pow_comm hg.le, hgrowth]
  obtain ⟨hl, hu⟩ := BalancedScales.suffix_ratio_bounds hlo hhi horder hzero hone m k
  rw [← balanced_suffix_eq_ratio lo hi theta m k hlo hhi hk] at hl hu
  have hl' := Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg hg.le _)) hl halpha
  have hu' := Real.rpow_le_rpow hq hu halpha
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hg.le _), hpow] at hl'
  rw [Real.mul_rpow (le_of_lt (one_div_pos.mpr hc)) (Real.rpow_nonneg hg.le _), hpow] at hu'
  exact ⟨hl', hu'⟩

/-- Explicit cutoff comparison proving b^(m-k)=Theta(r^alpha) for the
actual balanced construction. Both constants depend only on fixed data. -/
theorem balanced_cutoff_fine_count_bounds (lo hi b : ℕ) (theta alpha : ℝ) (m k r M : ℕ)
    (hlo : 0 < lo) (hhi : 0 < hi) (horder : lo ≤ hi)
    (hzero : 0 ≤ theta) (hone : theta ≤ 1) (hk : k ≤ m)
    (halpha : 0 ≤ alpha) (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (hqr : suffixScale (balancedRatios lo hi theta m) k ≤ r)
    (hrq : r ≤ M*suffixScale (balancedRatios lo hi theta m) k) (hM : 0 < M) :
    (1 / ((M:ℝ)^alpha * (1/((lo:ℝ)/hi))^alpha)) * (r:ℝ)^alpha ≤ (b:ℝ)^(m-k) ∧
    (b:ℝ)^(m-k) ≤ (1 / (((lo:ℝ)/hi)^alpha)) * (r:ℝ)^alpha := by
  have hc : (0:ℝ) < (lo:ℝ)/hi := div_pos (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hca := Real.rpow_pos_of_pos hc alpha
  have hcia := Real.rpow_pos_of_pos (one_div_pos.mpr hc) alpha
  have hma := Real.rpow_pos_of_pos (show (0:ℝ) < M by exact_mod_cast hM) alpha
  have hq : (0:ℝ) ≤ suffixScale (balancedRatios lo hi theta m) k := Nat.cast_nonneg _
  obtain ⟨hl, hu⟩ := balanced_suffix_power_bounds lo hi b theta alpha m k hlo hhi horder
    hzero hone hk halpha hgrowth
  have hqr' : (suffixScale (balancedRatios lo hi theta m) k : ℝ)^alpha ≤ (r:ℝ)^alpha :=
    Real.rpow_le_rpow hq (by exact_mod_cast hqr) halpha
  have hrq' : (r:ℝ)^alpha ≤ (M:ℝ)^alpha *
      (suffixScale (balancedRatios lo hi theta m) k : ℝ)^alpha := by
    have hh := Real.rpow_le_rpow (show (0:ℝ) ≤ r by positivity)
      (show (r:ℝ) ≤ (M:ℝ)*(suffixScale (balancedRatios lo hi theta m) k : ℝ) by exact_mod_cast hrq) halpha
    rwa [Real.mul_rpow (by positivity) hq] at hh
  constructor
  · have hh : (r:ℝ)^alpha ≤ ((M:ℝ)^alpha * (1/((lo:ℝ)/hi))^alpha) * (b:ℝ)^(m-k) := by
      nlinarith [mul_le_mul_of_nonneg_left hu hma.le]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (mul_pos hma hcia)).mpr
    nlinarith
  · rw [one_div_mul_eq_div]
    apply (le_div_iff₀ hca).mpr
    nlinarith

end FractionalDimension.CarrierGeometry
