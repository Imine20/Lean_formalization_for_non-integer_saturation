import GraphInterpolation.ConcreteRatioCuspV1

/-!
# Actual radial ratio profile on the entire standard modular domain

SOURCE_NOT_COMPILED. The truncated-domain plateau is derived from the actual
integral bound Im(g*z)<=max(Im(z),1/Im(z)), not an orbit-cover certificate.
Together with the actual cusp identity this identifies the ratio with the
fixed one-dimensional upper bump throughout Mathlib's actual domain. The
support is compact AFTER domain intersection. No quantitative Dirichlet bound,
finite Hilbert norm, or uniform spectral gap is asserted by this source.
-/

namespace GraphInterpolation.ConcreteRatioFDProfileV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteBumpCoreV1
open GraphInterpolation.ConcreteCutoffGeometryV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteRatioCuspV1
open scoped MatrixGroups Manifold ContDiff

noncomputable section

/-- The actual upper bump is one throughout its closed inner height range. -/
theorem bu_eq_one_of_im_le_twoY (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hheight : z.im ≤ 2 * Y) : bu (z.im / Y) = 1 := by
  have hpos : 0 < Y := by linarith
  apply bu.one_of_mem_closedBall
  change dist (z.im / Y) 0 ≤ (2 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg z.im_pos.le hpos.le)]
  exact (div_le_iff₀ hpos).mpr hheight

/-- Both actual seed formulas agree whenever the original upper factor is one. -/
theorem rhoY_eq_rho2Y_of_im_le_twoY (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hheight : z.im ≤ 2 * Y) : rhoY Y z = rhoY (2 * Y) z := by
  have hu := bu_eq_one_of_im_le_twoY Y hY z hheight
  have hw := bu_twoScale_eq_one Y hY z (by linarith)
  simp only [rhoY, hu, hw]

/-- Every actual integral translate stays below the plateau height on the truncated domain. -/
theorem pY_eq_p2Y_on_truncated_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hfd : z ∈ ModularGroup.fd) (hheight : z.im ≤ 2 * Y) : pY Y z = pY (2 * Y) z := by
  have hlow : (5 / 6 : ℝ) ≤ z.im :=
    (lt_of_lt_of_le five_sixths_lt_sqrt_three_halves
      (fd_im_ge_sqrt_three_halves z hfd)).le
  have hinv : 1 / z.im ≤ 2 * Y := by
    calc
      _ ≤ 1 / (5 / 6 : ℝ) := one_div_le_one_div_of_le (by norm_num) hlow
      _ ≤ 2 * Y := by
        norm_num
        linarith
  change (∑ᶠ g : IntegralGroup, rhoY Y (g • z)) =
    ∑ᶠ g : IntegralGroup, rhoY (2 * Y) (g • z)
  apply finsum_congr
  intro g
  have htranslate : (g • z).im ≤ 2 * Y :=
    (InitialGap.IntegralOrbitHeight20261016.im_le_max g z).trans (max_le hheight hinv)
  exact rhoY_eq_rho2Y_of_im_le_twoY Y hY (g • z) htranslate

/-- Actual core reproduction supplies a positive denominator, so this plateau is exactly one. -/
theorem ratioY_eq_one_on_truncated_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hfd : z ∈ ModularGroup.fd) (hheight : z.im ≤ 2 * Y) : ratioY Y z = 1 := by
  have h2Y : 4 ≤ 2 * Y := by linarith
  have hone : rhoY (2 * Y) z = 1 :=
    rhoY_eq_one_on_truncated_fd (2 * Y) h2Y z hfd (by linarith)
  have hbound := rhoY_le_pY (2 * Y) h2Y z
  rw [hone] at hbound
  have hpos : 0 < pY (2 * Y) z := lt_of_lt_of_le (by norm_num) hbound
  change pY Y z / pY (2 * Y) z = 1
  rw [pY_eq_p2Y_on_truncated_fd Y hY z hfd hheight]
  exact div_self (ne_of_gt hpos)

/-- On the ENTIRE actual standard domain, all horizontal periodization factors cancel. -/
theorem ratioY_eq_bu_on_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hfd : z ∈ ModularGroup.fd) : ratioY Y z = bu (z.im / Y) := by
  by_cases hheight : z.im ≤ 2 * Y
  · rw [ratioY_eq_one_on_truncated_fd Y hY z hfd hheight,
      bu_eq_one_of_im_le_twoY Y hY z hheight]
  · exact ratioY_eq_bu_of_twoY_le_im Y hY z (lt_of_not_ge hheight).le

/-- The actual closed support has the exported finite height bound. -/
theorem ratioY_tsupport_height_le (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (ratioY Y)) : z.im ≤ 3 * Y :=
  pY_tsupport_height_le Y hY z (ratioY_tsupport_subset_pY Y hz)

/-- The ratio support is genuinely compact on the standard domain, with no compactness premise. -/
theorem ratioY_fd_support_isCompact (Y : ℝ) (hY : 4 ≤ Y) :
    IsCompact (ModularGroup.fd ∩ tsupport (ratioY Y)) := by
  have hfd : IsClosed (ModularGroup.fd : Set ℍ) := by
    change IsClosed ({z : ℍ | (1 : ℝ) ≤ Complex.normSq (z : ℂ)} ∩
      {z : ℍ | abs z.re ≤ (1 / 2 : ℝ)})
    exact (isClosed_le continuous_const
      (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
      (isClosed_le UpperHalfPlane.continuous_re.abs continuous_const)
  apply (isCompact_supportBox Y).of_isClosed_subset
    (hfd.inter (show IsClosed (tsupport (ratioY Y)) from isClosed_closure))
  intro z hz
  have hlow := fd_im_ge_sqrt_three_halves z hz.1
  have hconstant := five_sixths_lt_sqrt_three_halves
  refine ⟨hz.1.2.trans (by norm_num), ?_, ratioY_tsupport_height_le Y hY z hz.2⟩
  linarith

end
end GraphInterpolation.ConcreteRatioFDProfileV1
