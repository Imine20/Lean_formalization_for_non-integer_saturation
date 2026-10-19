import GraphInterpolation.ConcreteRatioGeometryV1

/-!
# Actual radial cusp profile of the two-scale periodization ratio

SOURCE_NOT_COMPILED. The comparison uses the exact three-bump radii, the
actual integral parabolic/nonparabolic height formulas, and genuine modular
reduction. It does not enumerate an abelian surrogate for the integral group.
All original integral occurrences, including both central matrices, remain
in every finsum. No finite-overlap or positive-denominator certificate is
assumed. The quantitative Dirichlet estimate remains a separate obligation.
-/

namespace GraphInterpolation.ConcreteRatioCuspV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteRectangleV2 GraphInterpolation.ConcreteBumpSeedV1
open GraphInterpolation.ConcreteBumpCoreV1 GraphInterpolation.ConcreteCutoffGeometryV1
open GraphInterpolation.ConcreteRatioGeometryV1
open scoped MatrixGroups Manifold ContDiff

noncomputable section

/-- On the narrower seed's height range, the wider upper bump is exactly one. -/
theorem bu_twoScale_eq_one (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hheight : z.im ≤ 3 * Y) : bu (z.im / (2 * Y)) = 1 := by
  have hpos : 0 < 2 * Y := by linarith
  apply bu.one_of_mem_closedBall
  change dist (z.im / (2 * Y)) 0 ≤ (2 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg z.im_pos.le hpos.le)]
  apply (div_le_iff₀ hpos).mpr
  linarith

/-- The large separation of the two cutoff scales gives pointwise seed comparison. -/
theorem rhoY_le_rho2Y (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ) :
    rhoY Y z ≤ rhoY (2 * Y) z := by
  by_cases hz : rhoY Y z = 0
  · rw [hz]
    exact (rhoY_mem_Icc (2 * Y) z).1
  · have hb := rhoY_support_bounds Y hY z hz
    have hu := bu_twoScale_eq_one Y hY z hb.2.2.le
    have hbase : 0 ≤ bx z.re * (1 - bl z.im) :=
      mul_nonneg bx.nonneg (sub_nonneg.mpr bl.le_one)
    change bx z.re * (1 - bl z.im) * bu (z.im / Y) ≤
      bx z.re * (1 - bl z.im) * bu (z.im / (2 * Y))
    rw [hu, mul_one]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show bu (z.im / Y) ≤ 1 from bu.le_one) hbase

/-- Both actual seed orbit supports are finite, so pointwise comparison passes to their sums. -/
theorem pY_le_p2Y (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ) : pY Y z ≤ pY (2 * Y) z := by
  classical
  have h2Y : 4 ≤ 2 * Y := by linarith
  have hf : (Function.support (fun g : IntegralGroup => rhoY Y (g • z))).Finite :=
    finite_orbit_support (rhoY Y) (rhoY_hasCompactSupport Y hY) z
  have hg : (Function.support (fun g : IntegralGroup => rhoY (2 * Y) (g • z))).Finite :=
    finite_orbit_support (rhoY (2 * Y)) (rhoY_hasCompactSupport (2 * Y) h2Y) z
  let s : Finset IntegralGroup := hf.toFinset ∪ hg.toFinset
  have hleft : Function.support (fun g : IntegralGroup => rhoY Y (g • z)) ⊆
      (↑s : Set IntegralGroup) := by
    intro g h
    change g ∈ hf.toFinset ∪ hg.toFinset
    exact Finset.mem_union.mpr (Or.inl (hf.mem_toFinset.mpr h))
  have hright : Function.support (fun g : IntegralGroup => rhoY (2 * Y) (g • z)) ⊆
      (↑s : Set IntegralGroup) := by
    intro g h
    change g ∈ hf.toFinset ∪ hg.toFinset
    exact Finset.mem_union.mpr (Or.inr (hg.mem_toFinset.mpr h))
  change (∑ᶠ g : IntegralGroup, rhoY Y (g • z)) ≤
    ∑ᶠ g : IntegralGroup, rhoY (2 * Y) (g • z)
  rw [finsum_eq_sum_of_support_subset _ hleft, finsum_eq_sum_of_support_subset _ hright]
  exact Finset.sum_le_sum (fun g _ => rhoY_le_rho2Y Y hY (g • z))

/-- The actual ratio stays below one, including at zero denominator. -/
theorem ratioY_le_one (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ) : ratioY Y z ≤ 1 := by
  by_cases hz : pY (2 * Y) z = 0
  · simp only [ratioY, hz, div_zero]
    norm_num
  · have hpos : 0 < pY (2 * Y) z := (pY_nonneg (2 * Y) z).lt_of_ne' hz
    exact (div_le_one hpos).mpr (pY_le_p2Y Y hY z)

theorem ratioY_mem_Icc (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ) : ratioY Y z ∈ Icc (0 : ℝ) 1 :=
  ⟨ratioY_nonneg Y z, ratioY_le_one Y hY z⟩

/-- In the high strip, every full-group summand has the same vertical factor. -/
theorem rhoY_high_strip_factor (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hhigh : 2 < z.im) (hheight : z.im ≤ 3 * Y) (g : IntegralGroup) :
    rhoY Y (g • z) = bu (z.im / Y) * rhoY (2 * Y) (g • z) := by
  by_cases hc : g 1 0 = 0
  · have him := InitialGap.IntegralOrbitHeight20261016.im_eq_of_lowerLeft_zero g hc z
    have hl : bl z.im = 0 := by
      apply bl.zero_of_le_dist
      change (5 / 6 : ℝ) ≤ dist z.im 0
      rw [Real.dist_eq, sub_zero, abs_of_pos z.im_pos]
      linarith
    have hu := bu_twoScale_eq_one Y hY z hheight
    simp only [rhoY, him, hl, sub_zero, mul_one, hu]
    ring
  · have hsmall := GraphInterpolation.nonparabolic_height_le g hc z
    have hinv : 1 / z.im < (3 / 4 : ℝ) :=
      (div_lt_iff₀ z.im_pos).mpr (by nlinarith)
    have hl : bl (g • z).im = 1 := by
      apply bl.one_of_mem_closedBall
      change dist (g • z).im 0 ≤ (3 / 4 : ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_pos (g • z).im_pos]
      linarith
    simp only [rhoY, hl, sub_self, mul_zero, zero_mul]

/-- Scalar extraction is from the actual group finsum, without a word-count replacement. -/
theorem pY_high_strip_factor (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hhigh : 2 < z.im) (hheight : z.im ≤ 3 * Y) :
    pY Y z = bu (z.im / Y) * pY (2 * Y) z := by
  change (∑ᶠ g : IntegralGroup, rhoY Y (g • z)) =
    bu (z.im / Y) * ∑ᶠ g : IntegralGroup, rhoY (2 * Y) (g • z)
  calc
    _ = ∑ᶠ g : IntegralGroup, bu (z.im / Y) * rhoY (2 * Y) (g • z) := by
      apply finsum_congr
      intro g
      exact rhoY_high_strip_factor Y hY z hhigh hheight g
    _ = _ := (mul_finsum (fun g : IntegralGroup => rhoY (2 * Y) (g • z))
      (bu (z.im / Y))).symm

/-- Genuine modular reduction of a high point is parabolic and retains its actual height. -/
theorem p2Y_pos_on_high_strip (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hhigh : 2 < z.im) (hheight : z.im ≤ 3 * Y) : 0 < pY (2 * Y) z := by
  obtain ⟨g, hfd⟩ := ModularGroup.exists_smul_mem_fd z
  have hc : g 1 0 = 0 := by
    by_contra hne
    have hsmall := GraphInterpolation.nonparabolic_height_le g hne z
    have hinv : 1 / z.im < (5 / 6 : ℝ) :=
      (div_lt_iff₀ z.im_pos).mpr (by nlinarith)
    have hlow := fd_im_ge_sqrt_three_halves (g • z) hfd
    have hconstant := five_sixths_lt_sqrt_three_halves
    linarith
  have him := InitialGap.IntegralOrbitHeight20261016.im_eq_of_lowerLeft_zero g hc z
  have h2Y : 4 ≤ 2 * Y := by linarith
  apply periodize_pos_of_truncated_fd_representative (2 * Y) h2Y z
  refine ⟨g, hfd, ?_⟩
  rw [him]
  linarith

/-- The horizontal factor cancels on the actual open high strip. -/
theorem ratioY_eq_bu_on_high_strip (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hhigh : 2 < z.im) (hheight : z.im ≤ 3 * Y) : ratioY Y z = bu (z.im / Y) := by
  change pY Y z / pY (2 * Y) z = bu (z.im / Y)
  rw [pY_high_strip_factor Y hY z hhigh hheight]
  exact mul_div_cancel_right₀ _ (ne_of_gt (p2Y_pos_on_high_strip Y hY z hhigh hheight))

/-- The entire cusp, including both support boundaries and the zero-denominator region, is radial. -/
theorem ratioY_eq_bu_of_twoY_le_im (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hheight : 2 * Y ≤ z.im) : ratioY Y z = bu (z.im / Y) := by
  have hYpos : 0 < Y := by linarith
  by_cases htop : 3 * Y ≤ z.im
  · have hpzero : pY Y z = 0 := by
      by_contra hne
      exact (not_lt_of_ge htop) (pY_support_height_lt Y hY z hne)
    have hu : bu (z.im / Y) = 0 := by
      apply bu.zero_of_le_dist
      change (3 : ℝ) ≤ dist (z.im / Y) 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg z.im_pos.le hYpos.le)]
      exact (le_div_iff₀ hYpos).mpr htop
    simp only [ratioY, hpzero, zero_div, hu]
  · apply ratioY_eq_bu_on_high_strip Y hY z
    · linarith
    · exact (lt_of_not_ge htop).le

/-- The actual fixed lower rectangle is a plateau for the ratio cutoff itself. -/
theorem ratioY_eq_one_on_lowerRectangle (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ lowerRectangle) : ratioY Y z = 1 := by
  change abs z.re < (1 / 8 : ℝ) ∧ 2 < z.im ∧ z.im < 3 at hz
  have hheight : z.im ≤ 3 * Y := by linarith [hz.2.2]
  rw [ratioY_eq_bu_on_high_strip Y hY z hz.2.1 hheight]
  have hYpos : 0 < Y := by linarith
  apply bu.one_of_mem_closedBall
  change dist (z.im / Y) 0 ≤ (2 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg z.im_pos.le hYpos.le)]
  apply (div_le_iff₀ hYpos).mpr
  linarith [hz.2.2]

end
end GraphInterpolation.ConcreteRatioCuspV1
