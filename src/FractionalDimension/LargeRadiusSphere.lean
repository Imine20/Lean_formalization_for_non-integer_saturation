import FractionalDimension.BalancedSuffixCounting

set_option backward.isDefEq.respectTransparency false

namespace FractionalDimension.CarrierGeometry

/-- Explicit constants depending only on the fixed subdivision and exponent data. -/
noncomputable def largeSphereLower (lo hi : ℕ) (alpha : ℝ) : ℝ :=
  1 / (((128 * max lo hi : ℕ) : ℝ)^alpha * (1/((lo:ℝ)/hi))^alpha)

noncomputable def largeSphereUpper (lo hi b : ℕ) (alpha : ℝ) : ℝ :=
  ((b^(2*(2*(128*max lo hi)+3)) * (2^(2*(128*max lo hi)+3)*12) *
    (2^(2*(128*max lo hi)+3)*12) * 6 : ℕ) : ℝ) / ((lo:ℝ)/hi)^alpha

theorem largeSphere_constants_pos (lo hi b : ℕ) (alpha : ℝ)
    (hlo : 0 < lo) (hhi : 0 < hi) (hb : 0 < b) :
    0 < largeSphereLower lo hi alpha ∧ 0 < largeSphereUpper lo hi b alpha := by
  have hc : (0:ℝ) < (lo:ℝ)/hi := div_pos (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hM : (0:ℝ) < (128 * max lo hi : ℕ) := by
    exact_mod_cast (show 0 < 128 * max lo hi by omega)
  constructor
  · unfold largeSphereLower
    exact one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos (one_div_pos.mpr hc) _))
  · unfold largeSphereUpper
    apply div_pos _ (Real.rpow_pos_of_pos hc _)
    exact_mod_cast (show 0 < b^(2*(2*(128*max lo hi)+3)) * (2^(2*(128*max lo hi)+3)*12) *
      (2^(2*(128*max lo hi)+3)*12) * 6 by positivity)

/-- Actual large-radius spheres, uniformly over depth, encoding, and root.
The cutoff is constructed from the side bound, without assuming nonemptiness. -/
theorem balanced_large_sphere_bounds {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta alpha : ℝ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (hoddlo : Odd lo) (hoddhi : Odd hi)
    (horder : lo ≤ hi) (hzero : 0 ≤ theta) (hone : theta ≤ 1)
    (halpha : 0 < alpha) (hb : 2 ≤ b)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (m : ℕ) (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (c : Cell H (balancedRatios lo hi theta m).prod) (r : ℕ)
    (hr : 128 ≤ r) (hside : r ≤ (balancedRatios lo hi theta m).prod / 4) :
    largeSphereLower lo hi alpha * (r:ℝ)^(alpha+1) ≤
      (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
        (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ) ∧
    (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
        (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ) ≤
      largeSphereUpper lo hi b alpha * (r:ℝ)^(alpha+1) := by
  let S := balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi
  have hL : 0 < S.length := S.length_pos
  have hs : r ≤ S.length / 4 := hside
  obtain ⟨k, hk0, hkm, hcut, hcomp⟩ := exists_comparable_cutoff S (max lo hi) r
    (balancedRatios_le_max lo hi theta m) hr (by omega)
  have hlen : (balancedRatios lo hi theta m).length = m := by simp [balancedRatios]
  have hkm' : k ≤ m := by simpa only [S, balancedSubdivision, hlen] using hkm
  have hqr : suffixScale (balancedRatios lo hi theta m) k ≤ r := by
    change 128 * suffixScale (balancedRatios lo hi theta m) k ≤ r at hcut
    omega
  obtain ⟨hl, hu⟩ := balanced_cutoff_fine_count_bounds lo hi b theta alpha m k r
    (128*max lo hi) (by omega) (by omega) horder hzero hone hkm' halpha.le hgrowth
    hqr hcomp (by omega)
  have hlow := fineSphere_every_root_card_lower S encode c k r (by omega) (by omega)
  have hupp := sphere_card_upper_bounded_coarse S encode c k r (128*max lo hi)
    (by omega) hcut hcomp
  have hlowR : (b:ℝ)^(m-k) * (r+1:ℕ) ≤
      (Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} : ℝ) := by
    exact_mod_cast (by simpa only [S, balancedSubdivision, hlen] using hlow)
  have huppR : (Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} : ℝ) ≤
      ((b^(2*(2*(128*max lo hi)+3)) * (2^(2*(128*max lo hi)+3)*12) *
        (2^(2*(128*max lo hi)+3)*12) * 6 : ℕ) : ℝ) * r * (b:ℝ)^(m-k) := by
    exact_mod_cast (by simpa only [← Nat.card_eq_fintype_card, S, balancedSubdivision, hlen] using hupp)
  have hp : (r:ℝ)^(alpha+1) = (r:ℝ)^alpha * r := by
    rw [Real.rpow_add (by positivity : (0:ℝ) < r), Real.rpow_one]
  constructor
  · change largeSphereLower lo hi alpha * _ ≤ _
    rw [hp]
    have hh := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ r by positivity)
    have hbpow : (0:ℝ) ≤ (b:ℝ)^(m-k) := by positivity
    dsimp [largeSphereLower]
    calc
      _ ≤ (b:ℝ)^(m-k) * r := by simpa [mul_assoc] using hh
      _ ≤ (b:ℝ)^(m-k) * (r+1:ℕ) := mul_le_mul_of_nonneg_left (by norm_num) hbpow
      _ ≤ _ := hlowR
  · rw [hp]
    have hh := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ ((b^(2*(2*(128*max lo hi)+3)) * (2^(2*(128*max lo hi)+3)*12) *
        (2^(2*(128*max lo hi)+3)*12) * 6 : ℕ) : ℝ) * (r:ℝ) by positivity)
    apply huppR.trans
    convert hh using 1 <;> simp only [largeSphereUpper] <;> ring

end FractionalDimension.CarrierGeometry
