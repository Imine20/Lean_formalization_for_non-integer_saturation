import GraphInterpolation.ConcreteRatioFDProfileV1
import GraphInterpolation.ConcreteRadialCutoffCostV1
import InitialGap.PrincipalHyperbolicDifferential
import InitialGap.ModularArea
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Genuine FD cutoff-gradient cost for the actual invariant ratio

SOURCE_ONLY_NOT_COMPILED. The ratio profile is first proved on an OPEN strip
containing the ENTIRE closed modular domain. Thus its actual real differential
is identified even on the boundary; pointwise equality on the closed domain is
not used as a derivative certificate. Actual y^2 cotangent energy cancels the
canonical y^(-2) area density, and horizontal width one reduces the estimate to
the actual fixed-bump radial cost. No level, graph function, geometric energy
bound, or desired Poincare inequality is an input.
-/

namespace GraphInterpolation.ConcreteFDCutoffCostV1
open Set UpperHalfPlane MeasureTheory Filter Topology
open InitialGap.AnalyticDensity20261016 InitialGap.CanonicalUnfolding20261016
open InitialGap.PrincipalHyperbolicDifferential20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteBumpCoreV1
open GraphInterpolation.ConcreteCutoffGeometryV1 GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteRatioCuspV1 GraphInterpolation.ConcreteRatioFDProfileV1
open GraphInterpolation.ConcreteRadialCutoffCostV1
open scoped MatrixGroups Manifold ContDiff ENNReal BigOperators
noncomputable section

/-- Actual translate-height control also gives the plateau on a larger open strip. -/
theorem pY_eq_p2Y_on_openStrip_below (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hy : (5 / 6 : ℝ) < z.im) (hu : z.im ≤ 2 * Y) : pY Y z = pY (2 * Y) z := by
  have hi : 1 / z.im ≤ 2 * Y := by
    calc
      _ ≤ 1 / (5 / 6 : ℝ) := one_div_le_one_div_of_le (by norm_num) hy.le
      _ ≤ 2 * Y := by norm_num; linarith
  change (∑ᶠ g : IntegralGroup, rhoY Y (g • z)) =
    ∑ᶠ g : IntegralGroup, rhoY (2 * Y) (g • z)
  apply finsum_congr
  intro g
  exact rhoY_eq_rho2Y_of_im_le_twoY Y hY (g • z)
    ((InitialGap.IntegralOrbitHeight20261016.im_le_max g z).trans (max_le hu hi))

/-- Genuine seed positivity inside its open horizontal support, below the plateau height. -/
theorem rho2Y_pos_on_openStrip_below (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hx : abs z.re < (3 / 4 : ℝ)) (hy : (5 / 6 : ℝ) < z.im)
    (hu : z.im ≤ 2 * Y) : 0 < rhoY (2 * Y) z := by
  have hxpos : 0 < bx z.re := bx.pos_of_mem_ball (by
    change dist z.re 0 < (3 / 4 : ℝ)
    simpa only [Real.dist_eq, sub_zero] using hx)
  have hl : bl z.im = 0 := by
    apply bl.zero_of_le_dist
    change (5 / 6 : ℝ) ≤ dist z.im 0
    simpa only [Real.dist_eq, sub_zero, abs_of_pos z.im_pos] using hy.le
  have h2Y : 4 ≤ 2 * Y := by linarith
  have hb := bu_eq_one_of_im_le_twoY (2 * Y) h2Y z (by linarith : z.im ≤ 2 * (2 * Y))
  simpa only [rhoY, hl, hb, sub_zero, mul_one] using hxpos

/-- This OPEN neighborhood contains all of the closed modular domain, including its boundary. -/
theorem ratioY_eq_bu_on_openStrip (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hx : abs z.re < (3 / 4 : ℝ)) (hy : (5 / 6 : ℝ) < z.im) :
    ratioY Y z = bu (z.im / Y) := by
  by_cases hu : z.im ≤ 2 * Y
  · have h2Y : 4 ≤ 2 * Y := by linarith
    have hp : 0 < pY (2 * Y) z := lt_of_lt_of_le
      (rho2Y_pos_on_openStrip_below Y hY z hx hy hu) (rhoY_le_pY (2 * Y) h2Y z)
    change pY Y z / pY (2 * Y) z = bu (z.im / Y)
    rw [pY_eq_p2Y_on_openStrip_below Y hY z hy hu, div_self hp.ne',
      bu_eq_one_of_im_le_twoY Y hY z hu]
  · exact ratioY_eq_bu_of_twoY_le_im Y hY z (lt_of_not_ge hu).le

/-- Real ambient coordinates of the SAME actual invariant ratio. -/
def ambientRatioY (Y : ℝ) (w : ℂ) : ℝ := ratioY Y (UpperHalfPlane.ofComplex w)

/-- Local equality is established before taking ANY differential. -/
theorem ambientRatioY_eventuallyEq_radial_on_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hfd : z ∈ ModularGroup.fd) :
    ambientRatioY Y =ᶠ[𝓝 (z : ℂ)] (fun w : ℂ => psiY Y w.im) := by
  have hx : abs z.re < (3 / 4 : ℝ) := lt_of_le_of_lt hfd.2 (by norm_num)
  have hy : (5 / 6 : ℝ) < z.im :=
    lt_of_lt_of_le five_sixths_lt_sqrt_three_halves (fd_im_ge_sqrt_three_halves z hfd)
  have hnx : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), abs w.re < (3 / 4 : ℝ) :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hx
  have hny : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (5 / 6 : ℝ) < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hy
  filter_upwards [hnx, hny] with w hwx hwy
  have hw : 0 < w.im := by linarith
  simpa only [ambientRatioY, psiY, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.im, UpperHalfPlane.coe_mk] using
    ratioY_eq_bu_on_openStrip Y hY (⟨w, hw⟩ : ℍ) hwx hwy

/-- The actual real differential at every closed-domain point, not just almost everywhere. -/
theorem ambientRatioY_hasFDerivAt_on_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hfd : z ∈ ModularGroup.fd) :
    HasFDerivAt (ambientRatioY Y) ((deriv (psiY Y) z.im) • Complex.imCLM) (z : ℂ) := by
  have hd : HasDerivAt (psiY Y) (deriv (psiY Y) z.im) z.im :=
    ((psiY_contDiff Y).differentiable (by simp) z.im).hasDerivAt
  have hr : HasFDerivAt (fun w : ℂ => psiY Y w.im)
      ((deriv (psiY Y) z.im) • Complex.imCLM) (z : ℂ) :=
    hd.comp_hasFDerivAt (z : ℂ) Complex.imCLM.hasFDerivAt
  exact hr.congr_of_eventuallyEq (ambientRatioY_eventuallyEq_radial_on_fd Y hY z hfd)

/-- Genuine y^2-weighted cotangent norm of the actual ratio's real coordinate differential. -/
def fdCutoffEnergyY (Y : ℝ) (z : ℍ) : ℝ :=
  cotangentNormSq z (gradientCoordinates (fderiv ℝ (ambientRatioY Y) (z : ℂ)))

theorem fdCutoffEnergyY_on_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hfd : z ∈ ModularGroup.fd) :
    fdCutoffEnergyY Y z = z.im ^ 2 * (deriv (psiY Y) z.im) ^ 2 := by
  unfold fdCutoffEnergyY cotangentNormSq
  rw [(ambientRatioY_hasFDerivAt_on_fd Y hY z hfd).fderiv]
  simp [gradientCoordinates, Complex.normSq_apply, pow_two]

/-- Endpoints are included in this band; outside it the true derivative is locally constant. -/
theorem psiY_deriv_zero_outside_closed_band (Y : ℝ) (hY : 4 ≤ Y) (y : ℝ)
    (hy : 0 < y) (hn : y ∉ Icc (2 * Y) (3 * Y)) : deriv (psiY Y) y = 0 := by
  have hpos : 0 < Y := by linarith
  have hn' : y < 2 * Y ∨ 3 * Y < y := by simpa only [mem_Icc, not_and_or, not_le] using hn
  rcases hn' with hlo | hhi
  · have he : psiY Y =ᶠ[𝓝 y] (fun _ : ℝ => 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo 0 (2 * Y) from ⟨hy, hlo⟩)] with t ht
      apply bu.one_of_mem_closedBall
      change dist (t / Y) 0 ≤ (2 : ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ht.1.le hpos.le)]
      exact (div_le_iff₀ hpos).mpr ht.2.le
    rw [he.deriv_eq]
    simp
  · have he : psiY Y =ᶠ[𝓝 y] (fun _ : ℝ => 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds hhi] with t ht
      apply bu.zero_of_le_dist
      change (3 : ℝ) ≤ dist (t / Y) 0
      have htpos : 0 < t := lt_trans (by linarith : 0 < 3 * Y) ht
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos htpos hpos)]
      exact (le_div_iff₀ hpos).mpr ht.le
    rw [he.deriv_eq]
    simp

/-- Exact transport through the ACTUAL canonical upper-half-plane area definition. -/
theorem halfPlane_setLIntegral_coe (s : Set ℍ) (hs : MeasurableSet s)
    (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in s, F (z : ℂ) ∂halfPlaneArea) =
      ∫⁻ w in (fun z : ℍ => (z : ℂ)) '' s, areaWeight w * F w := by
  have hm : Measure.map (fun z : ℍ => (z : ℂ)) (halfPlaneArea.restrict s) =
      (volume.withDensity areaWeight).restrict ((fun z : ℍ => (z : ℂ)) '' s) := by
    rw [halfPlaneArea, halfPlane_embedding.restrict_comap, halfPlane_embedding.map_comap,
      Measure.restrict_restrict halfPlane_embedding.measurableSet_range]
    congr 1
    exact inter_eq_right.mpr (image_subset_range _ _)
  rw [← halfPlane_embedding.lintegral_map F, hm,
    restrict_withDensity (halfPlane_embedding.measurableSet_image.mpr hs)]
  exact lintegral_withDensity_eq_lintegral_mul _ (by unfold areaWeight; fun_prop) hF

/-- Cancellation is proved with the actual density, with no replacement measure. -/
theorem actual_area_density_cancel (y d : ℝ) (hy : y ≠ 0) :
    ENNReal.ofReal (1 / y ^ 2) * ENNReal.ofReal (y ^ 2 * d ^ 2) = ENNReal.ofReal (d ^ 2) := by
  rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (sq_nonneg y))]
  congr 1
  field_simp [hy]

/-- Width ONE of the actual modular domain gives the precise one-dimensional upper bound. -/
theorem fd_cutoff_energy_le_radial_band (Y : ℝ) (hY : 4 ≤ Y) :
    (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (fdCutoffEnergyY Y z) ∂halfPlaneArea) ≤
      ∫⁻ y in Ioo (2 * Y) (3 * Y), ENNReal.ofReal ((deriv (psiY Y) y) ^ 2) := by
  let G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((deriv (psiY Y) w.im) ^ 2)
  let E : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (w.im ^ 2 * (deriv (psiY Y) w.im) ^ 2)
  let B : Set ℂ := Complex.measurableEquivRealProd.symm ''
    (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (2 * Y) (3 * Y))
  let A : Set ℂ := (fun z : ℍ => (z : ℂ)) '' ModularGroup.fd
  have hd : Continuous (deriv (psiY Y)) := (psiY_contDiff Y).continuous_deriv (by simp)
  have hE : Measurable E := by dsimp [E]; fun_prop
  have hA : MeasurableSet A := halfPlane_embedding.measurableSet_image.mpr modularFD_measurable
  have hB : MeasurableSet B := Complex.measurableEquivRealProd.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Icc.prod measurableSet_Icc)
  have heq : EqOn G (B.indicator G) A := by
    rintro w ⟨z, hz, rfl⟩
    by_cases hy : z.im ∈ Icc (2 * Y) (3 * Y)
    · have hb : (z : ℂ) ∈ B := by
        refine ⟨(z.re, z.im), ⟨abs_le.mp hz.2, hy⟩, ?_⟩
        apply Complex.ext <;> rfl
      rw [indicator_of_mem hb]
    · have hg : G (z : ℂ) = 0 := by
        simp [G, psiY_deriv_zero_outside_closed_band Y hY z.im z.im_pos hy]
      simp only [Set.indicator]
      split_ifs <;> simp only [hg]
  calc
    _ = ∫⁻ z in ModularGroup.fd, E (z : ℂ) ∂halfPlaneArea :=
      setLIntegral_congr_fun modularFD_measurable (fun z hz => by
        change ENNReal.ofReal (fdCutoffEnergyY Y z) = ENNReal.ofReal (z.im ^ 2 * (deriv (psiY Y) z.im) ^ 2)
        rw [fdCutoffEnergyY_on_fd Y hY z hz])
    _ = ∫⁻ w in A, areaWeight w * E w := halfPlane_setLIntegral_coe _ modularFD_measurable E hE
    _ = ∫⁻ w in A, G w := setLIntegral_congr_fun hA (by
      rintro w ⟨z, hz, rfl⟩
      exact actual_area_density_cancel z.im (deriv (psiY Y) z.im) z.im_pos.ne')
    _ = ∫⁻ w in A, B.indicator G w := setLIntegral_congr_fun hA heq
    _ ≤ ∫⁻ w, B.indicator G w := setLIntegral_le_lintegral A _
    _ = ∫⁻ w in B, G w := lintegral_indicator hB G
    _ = ∫⁻ y in Icc (2 * Y) (3 * Y), ENNReal.ofReal ((deriv (psiY Y) y) ^ 2) := by
      rw [← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
      change (∫⁻ p : ℝ × ℝ in Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (2 * Y) (3 * Y),
        ENNReal.ofReal ((deriv (psiY Y) p.2) ^ 2) ∂(volume.prod volume)) = _
      rw [setLIntegral_prod _ (by fun_prop)]
      change (∫⁻ _x : ℝ in Icc (-(1 / 2 : ℝ)) (1 / 2),
        ∫⁻ y : ℝ in Icc (2 * Y) (3 * Y), ENNReal.ofReal ((deriv (psiY Y) y) ^ 2)) =
          ∫⁻ y : ℝ in Icc (2 * Y) (3 * Y), ENNReal.ofReal ((deriv (psiY Y) y) ^ 2)
      rw [setLIntegral_const]
      norm_num [Real.volume_Icc]
    _ = _ := setLIntegral_congr (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))).symm

/-- The same fixed actual-bump constant precedes EVERY scale and hence every level/function. -/
theorem exists_fd_cutoff_dirichlet_constant :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y : ℝ, 4 ≤ Y →
      (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (fdCutoffEnergyY Y z) ∂halfPlaneArea) ≤
        ENNReal.ofReal (D / Y) := by
  obtain ⟨D, hD, hbound⟩ := exists_radial_dirichlet_constant
  exact ⟨D, hD, fun Y hY => (fd_cutoff_energy_le_radial_band Y hY).trans (hbound Y hY)⟩

theorem fd_cutoff_dirichlet_lt_top (Y : ℝ) (hY : 4 ≤ Y) :
    (∫⁻ z in ModularGroup.fd, ENNReal.ofReal (fdCutoffEnergyY Y z) ∂halfPlaneArea) < ⊤ := by
  obtain ⟨D, hD, hbound⟩ := exists_fd_cutoff_dirichlet_constant
  exact (hbound Y hY).trans_lt ENNReal.ofReal_lt_top

end
end GraphInterpolation.ConcreteFDCutoffCostV1
