import FractionalDimension.CarrierPaths

namespace FractionalDimension.CarrierGeometry

theorem peer_balancedRatios_take (lo hi : ℕ) (theta : ℝ) (m k : ℕ) (hk : k≤m) :
    (balancedRatios lo hi theta m).take k = balancedRatios lo hi theta k := by
  apply List.ext_getElem <;> simp [balancedRatios,Nat.min_eq_left hk]

/-- The actual suffix spacing is exactly the quotient of the actual prefix
products, before any asymptotic comparison is applied. -/
theorem balanced_suffix_ratio {lo hi : ℕ} (hlo : 0<lo) (hhi : 0<hi)
    (theta : ℝ) (m k : ℕ) (hk : k≤m) :
    (suffixScale (balancedRatios lo hi theta m) k : ℝ) =
      (BalancedScales.scale lo hi theta m : ℝ)/BalancedScales.scale lo hi theta k := by
  have hmul : BalancedScales.scale lo hi theta k *
      suffixScale (balancedRatios lo hi theta m) k = BalancedScales.scale lo hi theta m := by
    rw [←balancedRatios_prod lo hi theta k,←balancedRatios_prod lo hi theta m,
      ←peer_balancedRatios_take lo hi theta m k hk]
    exact List.prod_take_mul_prod_drop _ _
  have hpos : (0:ℝ)<BalancedScales.scale lo hi theta k := by
    exact_mod_cast BalancedScales.scale_pos hlo hhi theta k
  apply (eq_div_iff (ne_of_gt hpos)).mpr
  have hreal : (BalancedScales.scale lo hi theta k:ℝ)*
      (suffixScale (balancedRatios lo hi theta m) k:ℝ)=BalancedScales.scale lo hi theta m := by exact_mod_cast hmul
  simpa only [mul_comm] using hreal

/-- Exact real-power comparison of actual fine digit count and actual suffix
spacing. Constants are independent of both family and cutoff indices. -/
theorem peer_balanced_suffix_power_bounds {lo hi : ℕ} (hlo : 0<lo) (hhi : 0<hi)
    (horder : lo≤hi) {theta alpha : ℝ} (ht0 : 0≤theta) (ht1 : theta≤1)
    (ha : 0≤alpha) (b : ℕ)
    (hb : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (m k : ℕ) (hk : k≤m) :
    ((lo:ℝ)/hi)^alpha * (b:ℝ)^(m-k) ≤
        (suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha ∧
    (suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha ≤
        (1/((lo:ℝ)/hi))^alpha * (b:ℝ)^(m-k) := by
  have hloR : (0:ℝ)<lo := by exact_mod_cast hlo
  have hhiR : (0:ℝ)<hi := by exact_mod_cast hhi
  have hc : 0<(lo:ℝ)/hi := div_pos hloR hhiR
  have hg := BalancedScales.growth_pos lo hi theta
  have hp : 0<BalancedScales.growth lo hi theta ^ ((m:ℝ)-k) := Real.rpow_pos_of_pos hg _
  have heq : (BalancedScales.growth lo hi theta ^ ((m:ℝ)-k))^alpha = (b:ℝ)^(m-k) := by
    calc
      _ = (BalancedScales.growth lo hi theta ^ alpha)^((m:ℝ)-k) := by
        rw [←Real.rpow_mul hg.le,←Real.rpow_mul hg.le]
        congr 1
        ring
      _ = (b:ℝ)^(m-k) := by rw [hb,←Nat.cast_sub hk,Real.rpow_natCast]
  obtain ⟨hl,hu⟩ := BalancedScales.suffix_ratio_bounds hlo hhi horder ht0 ht1 m k
  rw [←balanced_suffix_ratio hlo hhi theta m k hk] at hl hu
  constructor
  · have hpow := Real.rpow_le_rpow (mul_nonneg hc.le hp.le) hl ha
    rwa [Real.mul_rpow hc.le hp.le,heq] at hpow
  · have hpow := Real.rpow_le_rpow (by positivity) hu ha
    rwa [Real.mul_rpow (one_div_nonneg.mpr hc.le) hp.le,heq] at hpow

/-- The orientation used by all-center carrier ball counting. -/
theorem balanced_fine_count_comparison {lo hi : ℕ} (hlo : 0<lo) (hhi : 0<hi)
    (horder : lo≤hi) {theta alpha : ℝ} (ht0 : 0≤theta) (ht1 : theta≤1)
    (ha : 0≤alpha) (b : ℕ)
    (hb : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ)) :
    ∃ a A : ℝ, 0<a ∧ 0<A ∧ ∀ m k : ℕ, k≤m →
      a*(suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha ≤ (b:ℝ)^(m-k) ∧
      (b:ℝ)^(m-k) ≤ A*(suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha := by
  have hc : 0<(lo:ℝ)/hi := div_pos (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hl : 0<((lo:ℝ)/hi)^alpha := Real.rpow_pos_of_pos hc _
  have hu : 0<(1/((lo:ℝ)/hi))^alpha := Real.rpow_pos_of_pos (one_div_pos.mpr hc) _
  refine ⟨1/(1/((lo:ℝ)/hi))^alpha,1/((lo:ℝ)/hi)^alpha,
    one_div_pos.mpr hu,one_div_pos.mpr hl,?_⟩
  intro m k hk
  obtain ⟨h1,h2⟩ := peer_balanced_suffix_power_bounds hlo hhi horder ht0 ht1 ha b hb m k hk
  constructor
  · have hd : (suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha /
        (1/((lo:ℝ)/hi))^alpha ≤ (b:ℝ)^(m-k) :=
      (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using h2)
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using hd
  · have hd : (b:ℝ)^(m-k) ≤ (suffixScale (balancedRatios lo hi theta m) k:ℝ)^alpha /
        ((lo:ℝ)/hi)^alpha := (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using h1)
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using hd

end FractionalDimension.CarrierGeometry