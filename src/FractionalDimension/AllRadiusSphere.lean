import FractionalDimension.LargeRadiusSphereExtended
import FractionalDimension.SphereSmallRadii

namespace FractionalDimension.CarrierGeometry

/-- Explicit constants for the union of the small and large regimes. -/
noncomputable def allSphereLower (lo hi : ℕ) (alpha : ℝ) : ℝ :=
  min (1/(128:ℝ)^alpha) (largeSphereLower lo hi alpha)

noncomputable def smallSphereUpper (lo hi b : ℕ) (alpha : ℝ) : ℝ :=
  128*((1+9*(b:ℝ)^(4*(max lo hi)+4))*(1/(((lo:ℝ)/hi)^alpha)))

noncomputable def allSphereUpper (lo hi b : ℕ) (alpha : ℝ) : ℝ :=
  max (smallSphereUpper lo hi b alpha) (largeSphereUpper lo hi b alpha)

theorem allSphere_constants_pos (lo hi b : ℕ) (alpha : ℝ)
    (hlo : 0 < lo) (hhi : 0 < hi) (hb : 0 < b) :
    0 < allSphereLower lo hi alpha ∧ 0 < allSphereUpper lo hi b alpha := by
  obtain ⟨hl, hu⟩ := largeSphere_constants_pos lo hi b alpha hlo hhi hb
  constructor
  · exact lt_min (by positivity) hl
  · exact hu.trans_le (le_max_right _ _)

/-- Genuine actual balanced small-radius upper bound without a half-side restriction. -/
theorem balanced_actual_small_sphere_upper {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta alpha : ℝ) (m : ℕ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (horder : lo ≤ hi)
    (hoddlo : Odd lo) (hoddhi : Odd hi) (hb : 1 ≤ b)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (c : Cell H (balancedRatios lo hi theta m).prod) (r : ℕ)
    (hr : 1 ≤ r) (hs : r < 128) :
    (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
      (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ) ≤
      smallSphereUpper lo hi b alpha * (r:ℝ)^(alpha+1) := by
  let S := balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi
  let U : ℝ := 1/(((lo:ℝ)/hi)^alpha)
  have hU : 0 < U := by
    apply one_div_pos.mpr
    exact Real.rpow_pos_of_pos (div_pos (by exact_mod_cast (show 0<lo by omega))
      (by exact_mod_cast (show 0<hi by omega))) _
  have hscale : ∀ k, k ≤ S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha := by
    intro k hk
    have hkm : k ≤ m := by simpa [S, balancedSubdivision, balancedRatios] using hk
    have hh := balanced_fine_suffix_count_upper lo hi b theta alpha m k
      (by omega) (by omega) horder ht0 ht1 hkm ha hgrowth
    simpa [S, balancedSubdivision, balancedRatios, U] using hh
  exact actual_small_sphere_upper S encode (max lo hi) hb
    (balancedRatios_le_max lo hi theta m) alpha U ha hU hscale c r hr hs

/-- All integer radii in the actual Cell graph. Constants depend only on fixed
lo, hi, b, alpha; the lower bound holds up to half the side and the upper
bound holds globally, even when the sphere is empty. -/
theorem balanced_actual_all_radius_sphere_bounds {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta alpha : ℝ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (hoddlo : Odd lo) (hoddhi : Odd hi)
    (horder : lo ≤ hi) (hzero : 0 ≤ theta) (hone : theta ≤ 1)
    (halpha : 0 < alpha) (hb : 2 ≤ b)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (m : ℕ) (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (c : Cell H (balancedRatios lo hi theta m).prod) (r : ℕ) (hr : 1 ≤ r) :
    (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
      (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ) ≤
      allSphereUpper lo hi b alpha * (r:ℝ)^(alpha+1) ∧
    (r ≤ ((balancedRatios lo hi theta m).prod-1)/2 →
      allSphereLower lo hi alpha * (r:ℝ)^(alpha+1) ≤
        (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
          (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ)) := by
  have hp : 0 ≤ (r:ℝ)^(alpha+1) := Real.rpow_nonneg (by positivity) _
  by_cases hs : r < 128
  · have hu := balanced_actual_small_sphere_upper lo hi theta alpha m hlo hhi horder
      hoddlo hoddhi (by omega) hzero hone halpha.le hgrowth encode c r hr hs
    refine ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp), ?_⟩
    intro hh
    have hl := (balanced_actual_small_sphere_bounds lo hi theta alpha m hlo hhi horder
      hoddlo hoddhi (by omega) hzero hone halpha.le hgrowth encode).2.2 c r hr hs hh
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans hl.1
  · have hr128 : 128 ≤ r := by omega
    have hu := balanced_large_sphere_upper lo hi theta alpha hlo hhi hoddlo hoddhi
      horder hzero hone halpha hb hgrowth m encode c r hr128
    refine ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp), ?_⟩
    intro hh
    have hl := (balanced_large_half_sphere_bounds lo hi theta alpha hlo hhi hoddlo hoddhi
      horder hzero hone halpha hb hgrowth m encode c r hr128 hh).1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans hl

/-- Natural floor rounding for the manuscript's quarter-side interval. -/
theorem quarter_side_le_half (L : ℕ) (hL : 3 ≤ L) : L/4 ≤ (L-1)/2 := by omega

/-- The exponent conversion used with beta = alpha+2. -/
theorem sphere_exponent_eq (alpha : ℝ) : alpha+1 = (alpha+2)-1 := by ring

/-- Manuscript quarter-side sphere inequalities with beta = alpha+2. -/
theorem balanced_actual_quarter_sphere_bounds {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta alpha : ℝ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (hoddlo : Odd lo) (hoddhi : Odd hi)
    (horder : lo ≤ hi) (hzero : 0 ≤ theta) (hone : theta ≤ 1)
    (halpha : 0 < alpha) (hb : 2 ≤ b)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (m : ℕ) (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length)
    (hL : 3 ≤ (balancedRatios lo hi theta m).prod)
    (c : Cell H (balancedRatios lo hi theta m).prod) (r : ℕ)
    (hr : 1 ≤ r) (hquarter : r ≤ (balancedRatios lo hi theta m).prod/4) :
    allSphereLower lo hi alpha * (r:ℝ)^((alpha+2)-1) ≤
      (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
        (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ) ∧
    (Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
      (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r} : ℝ) ≤
      allSphereUpper lo hi b alpha * (r:ℝ)^((alpha+2)-1) := by
  obtain ⟨hu, hl⟩ := balanced_actual_all_radius_sphere_bounds lo hi theta alpha hlo hhi
    hoddlo hoddhi horder hzero hone halpha hb hgrowth m encode c r hr
  rw [← sphere_exponent_eq]
  exact ⟨hl (hquarter.trans (quarter_side_le_half _ hL)), hu⟩

end FractionalDimension.CarrierGeometry
