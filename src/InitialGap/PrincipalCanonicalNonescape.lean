import InitialGap.PrincipalFixedCuspCore
import InitialGap.PrincipalCanonicalSheetHardy

/-! Finite-coset summation for the unchanged canonical quotient measure.
The compact head is fixed by N,Y before all scalar functions. -/
noncomputable section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal BigOperators
namespace InitialGap.PrincipalCanonicalNonescape20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016
open PrincipalCompactEnergy20261016 PrincipalSheetHardy20261016
open PrincipalCanonicalStrip20261016 PrincipalCanonicalSheetHardy20261016
open PrincipalFixedCuspCore20261016 PrincipalLocalHomeomorphism20261016

lemma smoothScalar_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Continuous f := by
  apply (principalProjection_openQuotient N).isQuotientMap.continuous_iff.mpr
  have h : Continuous (fun z : ℍ => scalarLift N f (z : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (hf z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  simpa only [scalarLift, UpperHalfPlane.ofComplex_apply, Function.comp_def] using h

lemma band_indicator_integral (a b : ℝ) (F : ℍ → ℝ≥0∞) :
    (∫⁻ z in ModularGroup.fd, (fdBand a b).indicator F z ∂halfPlaneArea) =
      ∫⁻ z in fdBand a b, F z ∂halfPlaneArea := by
  rw [setLIntegral_indicator (fdBand_measurable a b),
    inter_eq_self_of_subset_left (fun z (hz : z ∈ fdBand a b) => hz.1)]

lemma band_le_core_sheet (N : ℕ) [NeZero N] (Y : ℝ)
    (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) (F : PrincipalSurface N → ℝ≥0∞) :
    (∫⁻ z in fdBand Y (2*Y), F (bundleMap N c.out z) ∂halfPlaneArea) ≤
      ∫⁻ z in ModularGroup.fd,
        (fixedCuspCore N Y).indicator F (bundleMap N c.out z) ∂halfPlaneArea := by
  rw [← band_indicator_integral]
  apply setLIntegral_mono' modularFD_measurable
  intro z hz
  by_cases hb : z ∈ fdBand Y (2*Y)
  · have hq := bundle_head_mem_fixedCuspCore N Y c z hb.1 hb.2.2
    simp only [indicator_of_mem hb, indicator_of_mem hq]
    exact le_refl _
  · simp only [indicator_of_notMem hb]
    exact zero_le _

lemma outside_core_le_tail_band (N : ℕ) [NeZero N] (f : PrincipalSurface N → ℝ)
    (Y B : ℝ) (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N)
    (hzero : ∀ g : IntegralGroup, ∀ z : ℍ, B ≤ z.im → f (bundleMap N g z) = 0) :
    (∫⁻ z in ModularGroup.fd, (fixedCuspCore N Y)ᶜ.indicator
      (fun q => ENNReal.ofReal (f q ^ 2)) (bundleMap N c.out z) ∂halfPlaneArea) ≤
      ∫⁻ z in fdBand (2*Y) B, ENNReal.ofReal (f (bundleMap N c.out z) ^ 2) ∂halfPlaneArea := by
  rw [← band_indicator_integral]
  apply setLIntegral_mono' modularFD_measurable
  intro z hz
  by_cases hq : bundleMap N c.out z ∈ fixedCuspCore N Y
  · simp [hq]
  · have hheight := outside_fixedCuspCore_height N Y c z hz hq
    by_cases hB : B ≤ z.im
    · simp [hq, hzero c.out z hB]
    · have hb : z ∈ fdBand (2*Y) B := ⟨hz,hheight.le,(lt_of_not_ge hB).le⟩
      simp [hq,hb]

lemma core_bundle_lintegral (N : ℕ) [NeZero N] (K : Set (PrincipalSurface N))
    (hK : MeasurableSet K) (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in K, F q ∂principalBundleMeasure N) =
      (1/2 : ℝ≥0∞) * ∑ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ z in ModularGroup.fd, K.indicator F (bundleMap N c.out z) ∂halfPlaneArea := by
  rw [← lintegral_indicator hK F]
  exact principalBundle_lintegral N (K.indicator F) (hF.indicator hK)

/-- Genuine canonical quotient nonescape on the original compact smooth core.
There is no function-dependent compact set in this conclusion. -/
theorem actual_compact_core_nonescape_lintegral (N : ℕ) [NeZero N]
    (Y : ℝ) (hY : 1 ≤ Y) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    (∫⁻ q, ENNReal.ofReal (f q ^ 2) ∂principalBundleMeasure N) ≤
      ENNReal.ofReal (1+32*CuspHardy.cutoffC^2) *
        (∫⁻ q in fixedCuspCore N Y, ENNReal.ofReal (f q ^ 2) ∂principalBundleMeasure N) +
      8 * dirichletEnergy N f hf.differentiable := by
  letI : BorelSpace (PrincipalSurface N) :=
    PrincipalChartMeasure20261016.principalSurface_borelSpace N
  let K := fixedCuspCore N Y
  let M : PrincipalSurface N → ℝ≥0∞ := fun q => ENNReal.ofReal (f q ^ 2)
  have hK : MeasurableSet K := fixedCuspCore_measurable N Y
  have hfm := (smoothScalar_continuous N f hf).measurable
  have hM : Measurable M := by unfold M; fun_prop
  have hE : Measurable (fun q => ENNReal.ofReal (energyDensity N f hf.differentiable q)) := by
    exact ENNReal.measurable_ofReal.comp (energyDensity_continuous N f hf).measurable
  obtain ⟨B,hB,hYB,hzero,hh⟩ := actual_canonical_sheet_cutoff_tail N f hf hc Y hY
  have hsheet (c : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) :
      (∫⁻ z in ModularGroup.fd, Kᶜ.indicator M (bundleMap N c.out z) ∂halfPlaneArea) ≤
        8 * (∫⁻ z in ModularGroup.fd,
          ENNReal.ofReal (energyDensity N f hf.differentiable (bundleMap N c.out z)) ∂halfPlaneArea) +
        ENNReal.ofReal (32*CuspHardy.cutoffC^2) *
          (∫⁻ z in ModularGroup.fd, K.indicator M (bundleMap N c.out z) ∂halfPlaneArea) := by
    apply (outside_core_le_tail_band N f Y B c hzero).trans
    apply (hh c.out).trans
    exact add_le_add
      (mul_le_mul_left' (lintegral_mono_set (fun z (hz : z ∈ fdBand Y B) => hz.1)) 8)
      (mul_le_mul_left' (band_le_core_sheet N Y c M) _)
  have hsum := Finset.sum_le_sum (fun c (hc : c ∈ Finset.univ) => hsheet c)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hscaled := mul_le_mul_left' hsum (1/2 : ℝ≥0∞)
  have hout : (∫⁻ q in Kᶜ, M q ∂principalBundleMeasure N) ≤
      8 * dirichletEnergy N f hf.differentiable +
      ENNReal.ofReal (32*CuspHardy.cutoffC^2) *
        (∫⁻ q in K, M q ∂principalBundleMeasure N) := by
    rw [core_bundle_lintegral N Kᶜ hK.compl M hM,
      core_bundle_lintegral N K hK M hM, dirichletEnergy,
      principalBundle_lintegral N _ hE]
    convert hscaled using 1
    ring
  change (∫⁻ q, M q ∂principalBundleMeasure N) ≤ _
  calc
    (∫⁻ q, M q ∂principalBundleMeasure N) =
        (∫⁻ q in K, M q ∂principalBundleMeasure N) +
        (∫⁻ q in Kᶜ, M q ∂principalBundleMeasure N) := (lintegral_add_compl M hK).symm
    _ ≤ (∫⁻ q in K, M q ∂principalBundleMeasure N) +
        (8 * dirichletEnergy N f hf.differentiable +
        ENNReal.ofReal (32*CuspHardy.cutoffC^2) *
        (∫⁻ q in K, M q ∂principalBundleMeasure N)) := add_le_add_left hout _
    _ = _ := by
      rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity), ENNReal.ofReal_one]
      ring

/-- The same canonical estimate as a real Bochner integral. All finiteness is
derived from the actual compact smooth function and original finite measure. -/
theorem actual_compact_core_nonescape_integral (N : ℕ) [NeZero N]
    (Y : ℝ) (hY : 1 ≤ Y) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    (∫ q, f q ^ 2 ∂principalBundleMeasure N) ≤
      (1+32*CuspHardy.cutoffC^2) *
        (∫ q in fixedCuspCore N Y, f q ^ 2 ∂principalBundleMeasure N) +
      8 * (∫ q, energyDensity N f hf.differentiable q ∂principalBundleMeasure N) := by
  letI : BorelSpace (PrincipalSurface N) :=
    PrincipalChartMeasure20261016.principalSurface_borelSpace N
  have hcs : HasCompactSupport (fun q => f q ^ 2) := hc.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hI : Integrable (fun q => f q ^ 2) (principalBundleMeasure N) :=
    ((smoothScalar_continuous N f hf).pow 2).integrable_of_hasCompactSupport hcs
  have hE := compact_energy_integrable N f hf hc
  have hn (q : PrincipalSurface N) : 0 ≤ f q ^ 2 := sq_nonneg _
  have h := actual_compact_core_nonescape_lintegral N Y hY f hf hc
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn),
    ← ofReal_integral_eq_lintegral_ofReal hI.restrict (ae_of_all _ hn), dirichletEnergy,
    ← ofReal_integral_eq_lintegral_ofReal hE
      (ae_of_all _ (energyDensity_nonneg N f hf.differentiable)),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1+32*CuspHardy.cutoffC^2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (integral_nonneg hn))
      (mul_nonneg (by norm_num) (integral_nonneg (energyDensity_nonneg N f hf.differentiable)))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (by positivity) (integral_nonneg hn))
    (mul_nonneg (by norm_num) (integral_nonneg (energyDensity_nonneg N f hf.differentiable))))).mp h

end InitialGap.PrincipalCanonicalNonescape20261016
