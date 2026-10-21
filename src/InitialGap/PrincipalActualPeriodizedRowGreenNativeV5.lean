import InitialGap.PrincipalLocalTraceGreen
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Auxiliary.WeakSpectralSmoothing20261016.SmoothRowsV6
import InitialGap.PrincipalInvariantEnergy
import InitialGap.PrincipalGradientHilbertForm
import InitialGap.PrincipalUnfolding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Auxiliary.WeakSpectralSmoothing20261016.KernelWeakTestsV5
import InitialGap.ContinuousCutoff
import InitialGap.PrincipalCompactEnergy
import InitialGap.PrincipalLocalSecondGreen
import InitialGap.PrincipalLiftedClassicalLaplacian
import InitialGap.GlobalMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import InitialGap.PrincipalGradientOperator
import GraphInterpolation.Periodization
import Mathlib.MeasureTheory.Measure.WithDensity
import InitialGap.PrincipalClassicalCoordinateTrace

set_option maxHeartbeats 1000000

/- Consolidated source: InitialGap.PrincipalAmbientCompactGreen; standalone draft retained. -/

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ContDiff Manifold
namespace InitialGap.PrincipalAmbientCompactGreen20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalLocalWeakTesting20261016 PrincipalLocalSecondGreen20261016

/-- A genuine Euclidean cutoff enclosing an arbitrary compact upper-half-plane
set. No single quotient chart is required to contain that set. -/
lemma exists_upper_cutoff (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ {w : ℂ | 0 < w.im}) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {w : ℂ | 0 < w.im} ∧
      ∀ w ∈ K, χ =ᶠ[𝓝 w] (fun _ => 1) := by
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨L,hLc,hLclosed,hKL,hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨χ,hχone,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ,ℂ)) hK.isClosed hKL
  have hs : tsupport (χ : ℂ → ℝ) ⊆ L :=
    closure_minimal (by
      intro w hw
      by_contra hn
      exact hw (hχzero w hn)) hLclosed
  refine ⟨χ,χ.contMDiff.contDiff,hLc.of_isClosed_subset isClosed_closure hs,hs.trans hLU,?_⟩
  intro w hw
  exact hχone.filter_mono (nhds_le_nhdsSet hw)

lemma upper_cutoff_lift_smooth (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ {w : ℂ | 0 < w.im}) :
    ContDiff ℝ ∞ (fun w => χ w * scalarLift N f w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hf ⟨w,hsχ hw⟩)
  · have he : (fun w => χ w * scalarLift N f w) =ᶠ[𝓝 w] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with u hu
      simp [hu]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- Ambient compact-seed IBP for the actual scalar lift, on arbitrarily large
compact upper supports. Cutoff derivatives cancel by proved eventual equality. -/
lemma ambient_directional_green (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ {w : ℂ | 0 < w.im})
    (v : ℂ) :
    (∫ w : ℂ, φ w * coordinateDeriv v (scalarLift N f) w) =
      -∫ w : ℂ, coordinateDeriv v φ w * scalarLift N f w := by
  obtain ⟨χ,hχ,hcχ,hsχ,hχone⟩ := exists_upper_cutoff (tsupport φ) hcφ hsφ
  let u : ℂ → ℝ := fun w => χ w * scalarLift N f w
  have hu : ContDiff ℝ ∞ u := upper_cutoff_lift_smooth N f hf χ hχ hsχ
  have hcu : HasCompactSupport u := hcχ.mul_right
  have hdφ := (coordinateDeriv_smooth v φ hφ).continuous
  have hdu := (coordinateDeriv_smooth v u hu).continuous
  have hi1 : Integrable (fun w => coordinateDeriv v φ w * u w) :=
    (hdφ.mul hu.continuous).integrable_of_hasCompactSupport hcu.mul_left
  have hi2 : Integrable (fun w => φ w * coordinateDeriv v u w) :=
    (hφ.continuous.mul hdu).integrable_of_hasCompactSupport hcφ.mul_right
  have hi3 : Integrable (fun w => φ w * u w) :=
    (hφ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hcφ.mul_right
  have he1 : (fun w => φ w * coordinateDeriv v (scalarLift N f) w) =
      (fun w => φ w * coordinateDeriv v u w) := by
    funext w
    by_cases hw : w ∈ tsupport φ
    · have he : u =ᶠ[𝓝 w] scalarLift N f := by
        filter_upwards [hχone w hw] with a ha
        simp [u,ha]
      unfold coordinateDeriv
      rw [he.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hw]
      simp
  have he2 : (fun w => coordinateDeriv v φ w * scalarLift N f w) =
      (fun w => coordinateDeriv v φ w * u w) := by
    funext w
    by_cases hw : w ∈ tsupport φ
    · have hv : χ w = 1 := (hχone w hw).eq_of_nhds
      simp [u,hv]
    · have hz : coordinateDeriv v φ w = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hw (coordinateDeriv_tsupport v φ h))
      simp [hz]
  rw [he1,he2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun x _ => (hφ.differentiable (by simp)) x)
    (fun x _ => (hu.differentiable (by simp)) x)

#print axioms ambient_directional_green
end InitialGap.PrincipalAmbientCompactGreen20261016
end

/- Consolidated source: InitialGap.PrincipalActualSeedTest; standalone draft retained. -/

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ContDiff
namespace InitialGap.PrincipalActualSeedTest20261016
open AnalyticDensity20261016 PrincipalAmbientCompactGreen20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- The actual normalized smooth radial seed has a genuine globally smooth
compact Euclidean test representative with support strictly in the upper domain.
The original seed and its canonical normalizing integral are unchanged. -/
theorem exists_actual_seed_test {R : ℝ} (hR : 0 < R) (z : ℍ) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ {u : ℂ | 0 < u.im} ∧
      ∀ w : ℍ, ψ (w : ℂ) = normalizedSeed R z w := by
  let K : Set ℂ := (fun w : ℍ => (w : ℂ)) '' tsupport (normalizedSeed R z)
  have hK : IsCompact K :=
    (normalizedSeed_hasCompactSupport hR z).image UpperHalfPlane.continuous_coe
  have hKU : K ⊆ {u : ℂ | 0 < u.im} := by
    rintro u ⟨w,hw,rfl⟩
    exact w.im_pos
  obtain ⟨χ,hχ,hcχ,hsχ,hχone⟩ := exists_upper_cutoff K hK hKU
  let ψ : ℂ → ℝ := fun u => χ u * complexNormalizedSeed R z u
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ tsupport χ
    · exact hχ.contDiffAt.mul (complexNormalizedSeed_contDiffAt R z ⟨u,hsχ hu⟩)
    · have he : ψ =ᶠ[𝓝 u] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu] with v hv
        simp [ψ,hv]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hsψ : tsupport ψ ⊆ tsupport χ := by
    apply closure_minimal _ isClosed_closure
    intro u hu
    apply subset_closure
    intro hz
    exact hu (by simp [ψ,hz])
  refine ⟨ψ,hψ,hcχ.of_isClosed_subset isClosed_closure hsψ,hsψ.trans hsχ,?_⟩
  intro w
  change χ (w : ℂ) * complexNormalizedSeed R z (w : ℂ) = _
  rw [complexNormalizedSeed_actual]
  by_cases hw : w ∈ tsupport (normalizedSeed R z)
  · have hk : (w : ℂ) ∈ K := ⟨w,hw,rfl⟩
    rw [(hχone (w : ℂ) hk).eq_of_nhds,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hw,mul_zero]

#print axioms exists_actual_seed_test
end InitialGap.PrincipalActualSeedTest20261016
end

/- Consolidated source: InitialGap.PrincipalMixedEnergyCovariance; standalone draft retained. -/

noncomputable section
open UpperHalfPlane
namespace InitialGap.PrincipalMixedEnergyCovariance20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalInvariantEnergy20261016

/-- The actual bilinear cometric pairing, before quotient descent. -/
def mixedCotangent (z : ℍ) (L K : ℂ →L[ℝ] ℝ) : ℝ :=
  z.im ^ 2 * (L 1 * K 1 + L Complex.I * K Complex.I)

lemma mixedCotangent_covariance (L K : ℂ →L[ℝ] ℝ)
    (g : IntegralGroup) (z : ℍ) :
    mixedCotangent z (L.comp (mobiusDifferential g z))
      (K.comp (mobiusDifferential g z)) = mixedCotangent (g • z) L K := by
  have ha := scalar_energy_covariance (L + K) g z
  have hl := scalar_energy_covariance L g z
  have hk := scalar_energy_covariance K g z
  simp only [cotangentNormSq, gradientCoordinates, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply] at ha hl hk
  unfold mixedCotangent
  simp only [ContinuousLinearMap.comp_apply]
  nlinarith [ha, hl, hk]

/-- Only the proved first derivative covariance is needed for energy unfolding. -/
lemma scalar_mixed_invariant (N : ℕ) (f k : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (hk : DifferentiableScalar N k)
    (g : CongruenceSubgroup.Gamma N) (z : ℍ) :
    mixedCotangent z (fderiv ℝ (scalarLift N f) (z : ℂ))
      (fderiv ℝ (scalarLift N k) (z : ℂ)) =
    mixedCotangent (g • z) (fderiv ℝ (scalarLift N f) ((g • z : ℍ) : ℂ))
      (fderiv ℝ (scalarLift N k) ((g • z : ℍ) : ℂ)) := by
  rw [scalar_differential_covariance N f hf g z,
    scalar_differential_covariance N k hk g z]
  exact mixedCotangent_covariance _ _ g.val z

#print axioms scalar_mixed_invariant
end InitialGap.PrincipalMixedEnergyCovariance20261016
end

/- Consolidated source: InitialGap.PrincipalActualRowDerivative; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter
open scoped ContDiff BigOperators
namespace InitialGap.PrincipalActualRowDerivative20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016
open PrincipalHyperbolicDifferential20261016 PrincipalSmoothAtlas20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- Derivative of the ACTUAL quotient row as a finite sum of actual seed
pullbacks. The same finite alphabet annihilates every omitted derivative. -/
theorem actual_row_derivative (N : ℕ) {R : ℝ} (hR : 0 < R) (z w : ℍ)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hactual : ∀ v : ℍ, ψ (v : ℂ) = normalizedSeed R z v) :
    ∃ s : Finset (CongruenceSubgroup.Gamma N),
      fderiv ℝ (scalarLift N (kernelRow N R (principalProjection N z))) (w : ℂ) =
        ∑ h ∈ s, (fderiv ℝ ψ ((h • w : ℍ) : ℂ)).comp (mobiusDifferential h.val w) ∧
      ∀ h ∉ s, (fderiv ℝ ψ ((h • w : ℍ) : ℂ)).comp (mobiusDifferential h.val w) = 0 := by
  classical
  obtain ⟨U,hU,hfinite⟩ := normalizedSeed_gamma_locallyFinite N hR z w
  let s := hfinite.toFinset
  have hz (h : CongruenceSubgroup.Gamma N) (hh : h ∉ s) (v : ℍ) (hv : v ∈ U) :
      normalizedSeed R z (h • v) = 0 := by
    by_contra hn
    apply hh
    exact (hfinite.mem_toFinset).2 ⟨v,hn,hv⟩
  have hc : ContinuousAt (UpperHalfPlane.ofComplex : ℂ → ℍ) (w : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by
      change (w : ℂ) ∈ (fun v : ℍ => (v : ℂ)) '' Set.univ
      exact ⟨w,Set.mem_univ _,rfl⟩)
  have hUnear : ∀ᶠ u : ℂ in 𝓝 (w : ℂ), UpperHalfPlane.ofComplex u ∈ U := by
    apply hc.eventually
    change U ∈ 𝓝 (UpperHalfPlane.ofComplex (w : ℂ))
    simpa only [UpperHalfPlane.ofComplex_apply] using hU
  have hopen : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have hval (h : CongruenceSubgroup.Gamma N) (u : ℂ) (hu : 0 < u.im) :
      ψ (complexMobius h.val u) = normalizedSeed R z (h • UpperHalfPlane.ofComplex u) := by
    let v : ℍ := ⟨u,hu⟩
    have hv : (v : ℂ) = u := rfl
    rw [← hv,mobius_actual,hactual,UpperHalfPlane.ofComplex_apply]
    rfl
  have he : scalarLift N (kernelRow N R (principalProjection N z)) =ᶠ[𝓝 (w : ℂ)]
      (fun u : ℂ => ∑ h ∈ s, ψ (complexMobius h.val u)) := by
    filter_upwards [hUnear,hopen.mem_nhds w.im_pos] with u huU hu
    change kernelRow N R (principalProjection N z)
      (principalProjection N (UpperHalfPlane.ofComplex u)) = _
    rw [kernelRow_projection N hR]
    rw [finsum_eq_sum_of_support_subset _ (by
      intro h hh
      by_contra hn
      exact hh (hz h hn _ huU))]
    apply Finset.sum_congr rfl
    intro h hh
    exact (hval h u hu).symm
  have hd (h : CongruenceSubgroup.Gamma N) :
      HasFDerivAt (fun u : ℂ => ψ (complexMobius h.val u))
        ((fderiv ℝ ψ ((h • w : ℍ) : ℂ)).comp (mobiusDifferential h.val w)) (w : ℂ) := by
    have ht := (hψ.differentiable (by simp) (complexMobius h.val (w : ℂ))).hasFDerivAt.comp
      (w : ℂ) (mobius_hasFDerivAt_real h.val (w : ℂ) w.im_pos)
    set_option backward.isDefEq.respectTransparency false in
      simpa only [mobius_actual, Function.comp_def, Subgroup.smul_def] using ht
  refine ⟨s,((HasFDerivAt.fun_sum (fun h (_ : h ∈ s) => hd h)).congr_of_eventuallyEq he).fderiv,?_⟩
  intro h hh
  have hezero : (fun u : ℂ => ψ (complexMobius h.val u)) =ᶠ[𝓝 (w : ℂ)] (fun _ => 0) := by
    filter_upwards [hUnear,hopen.mem_nhds w.im_pos] with u huU hu
    rw [hval h u hu,hz h hh _ huU]
  rw [← (hd h).fderiv,hezero.fderiv_eq,fderiv_const_apply]

#print axioms actual_row_derivative
end InitialGap.PrincipalActualRowDerivative20261016
end

/- Consolidated source: InitialGap.PrincipalCoreMixedEnergy; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory
namespace InitialGap.PrincipalCoreMixedEnergy20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalMeasurableGradient20261016 PrincipalGradientOperator20261016
open PrincipalL2GradientDomain20261016 PrincipalGradientHilbertForm20261016
open PrincipalMixedEnergyCovariance20261016

def mixedDensity (N : ℕ) (hN : 3 ≤ N) (f k : PrincipalSurface N → ℝ)
    (q : PrincipalSurface N) : ℝ :=
  inner ℝ (frameGradient N hN f q) (frameGradient N hN k q)

lemma mixedDensity_selected (N : ℕ) (hN : 3 ≤ N) (f k : PrincipalSurface N → ℝ)
    (q : PrincipalSurface N) :
    mixedDensity N hN f k q = mixedCotangent (selectedLift N hN q)
      (fderiv ℝ (scalarLift N f) (selectedLift N hN q : ℂ))
      (fderiv ℝ (scalarLift N k) (selectedLift N hN q : ℂ)) := by
  simp [mixedDensity,frameGradient,orthonormalGradient,mixedCotangent,
    gradientCoordinates,Complex.inner]
  <;> ring

/-- The inner product in the actual measurable frame equals the genuine
cometric pairing in EVERY lift, not only the selected representative. -/
lemma mixedDensity_projection (N : ℕ) (hN : 3 ≤ N) (f k : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (hk : DifferentiableScalar N k) (w : ℍ) :
    mixedDensity N hN f k (principalProjection N w) =
      mixedCotangent w (fderiv ℝ (scalarLift N f) (w : ℂ))
        (fderiv ℝ (scalarLift N k) (w : ℂ)) := by
  rw [mixedDensity_selected]
  have he := selectedLift_projection N hN (principalProjection N w)
  obtain ⟨g,hg⟩ := Quotient.exact he
  rw [← hg]
  exact (scalar_mixed_invariant N f k hf hk g w).symm

/-- Exact original core bilinear energy, with the canonical measure. -/
lemma core_energy_integral (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (f k : compactSmoothSpace N) :
    energyBilinear N (coreHilbertLift N (scalarCoreEquiv N f))
      (coreHilbertLift N (scalarCoreEquiv N k)) =
      ∫ q, mixedDensity N hN.out f k q ∂principalBundleMeasure N := by
  change inner ℝ (l2GradientOperator N (scalarCoreEquiv N f))
    (l2GradientOperator N (scalarCoreEquiv N k)) = _
  rw [l2GradientOperator_scalarCoreEquiv,l2GradientOperator_scalarCoreEquiv,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradientL2_ae N hN.out f f.property.1 f.property.2,
    gradientL2_ae N hN.out k k.property.1 k.property.2] with q hf hk
  change inner ℝ (gradientL2 N hN.out f f.property.1 f.property.2 q)
    (gradientL2 N hN.out k k.property.1 k.property.2 q) = _
  rw [hf,hk]
  rfl

#print axioms core_energy_integral
#print axioms mixedDensity_projection
end InitialGap.PrincipalCoreMixedEnergy20261016
end

/- Consolidated source: InitialGap.PrincipalSignedUnfolding; standalone draft retained. -/

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace InitialGap.PrincipalSignedUnfolding20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016

/-- Real principal periodization via its positive and negative parts.
The integral theorem below derives finiteness from ambient absolute integrability. -/
def signedPeriodization (N : ℕ) (f : ℍ → ℝ) (q : PrincipalSurface N) : ℝ :=
  (quotientPeriodization N (fun w => ENNReal.ofReal (f w)) q).toReal -
  (quotientPeriodization N (fun w => ENNReal.ofReal (-f w)) q).toReal

lemma positive_periodization_integrable (N : ℕ) [NeZero N]
    (f : ℍ → ℝ≥0∞) (hm : Measurable f) (hi : ∫⁻ w, f w ∂halfPlaneArea ≠ ∞) :
    Integrable (fun q => (quotientPeriodization N f q).toReal) (principalBundleMeasure N) := by
  apply integrable_toReal_of_lintegral_ne_top
    (quotientPeriodization_measurable N f hm).aemeasurable
  rwa [principal_unfolding N f hm]

lemma positive_periodization_integral (N : ℕ) [NeZero N]
    (f : ℍ → ℝ≥0∞) (hm : Measurable f) (hi : ∫⁻ w, f w ∂halfPlaneArea ≠ ∞) :
    (∫ q, (quotientPeriodization N f q).toReal ∂principalBundleMeasure N) =
      (∫⁻ w, f w ∂halfPlaneArea).toReal := by
  rw [integral_toReal (quotientPeriodization_measurable N f hm).aemeasurable]
  · rw [principal_unfolding N f hm]
  · apply ae_lt_top (quotientPeriodization_measurable N f hm)
    rwa [principal_unfolding N f hm]

lemma parts_finite {f : ℍ → ℝ} (hf : Integrable f halfPlaneArea) :
    ∫⁻ w, ENNReal.ofReal (f w) ∂halfPlaneArea ≠ ∞ := by
  have hh := (lintegral_ofReal_ne_top_iff_integrable hf.pos_part.aestronglyMeasurable
    (ae_of_all _ (fun w => le_max_right (f w) 0))).2 hf.pos_part
  simpa using hh

/-- Genuine signed unfolding for the actual canonical measure and all L1 seeds.
The literal central normalization is inherited from principal_unfolding. -/
theorem signed_unfolding (N : ℕ) [NeZero N] (f : ℍ → ℝ)
    (hm : Measurable f) (hi : Integrable f halfPlaneArea) :
    Integrable (signedPeriodization N f) (principalBundleMeasure N) ∧
    (∫ q, signedPeriodization N f q ∂principalBundleMeasure N) =
      ∫ w, f w ∂halfPlaneArea := by
  have hp := parts_finite hi
  have hn := parts_finite hi.neg
  have mp : Measurable (fun w => ENNReal.ofReal (f w)) := hm.ennreal_ofReal
  have mn : Measurable (fun w => ENNReal.ofReal (-f w)) := hm.neg.ennreal_ofReal
  have ip := positive_periodization_integrable N _ mp hp
  have ineg := positive_periodization_integrable N _ mn hn
  refine ⟨ip.sub ineg, ?_⟩
  change (∫ q, (quotientPeriodization N (fun w => ENNReal.ofReal (f w)) q).toReal -
    (quotientPeriodization N (fun w => ENNReal.ofReal (-f w)) q).toReal ∂principalBundleMeasure N) = _
  rw [integral_sub ip ineg,
    positive_periodization_integral N _ mp hp,
    positive_periodization_integral N _ mn hn]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi).symm

#print axioms signed_unfolding
end InitialGap.PrincipalSignedUnfolding20261016
end

/- Consolidated source: InitialGap.PrincipalSignedFiniteOrbit; standalone draft retained. -/

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal BigOperators
namespace InitialGap.PrincipalSignedUnfolding20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016

/-- For a genuine finite orbit sum the signed integral construction has exactly
its usual algebraic value, with no replacement of the geometric seed. -/
lemma signedPeriodization_projection_of_finite (N : ℕ) (f : ℍ → ℝ) (w : ℍ)
    (s : Finset (CongruenceSubgroup.Gamma N))
    (hs : ∀ h ∉ s, f (h • w) = 0) :
    signedPeriodization N f (principalProjection N w) = ∑ h ∈ s, f (h • w) := by
  classical
  unfold signedPeriodization
  simp only [quotientPeriodization_projection, principalPeriodization]
  rw [tsum_eq_sum (s := s) (fun h hh => by rw [hs h hh]; simp),
    tsum_eq_sum (s := s) (fun h hh => by rw [hs h hh]; simp),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  simp only [ENNReal.toReal_ofReal']
  rcases le_total 0 (f (h • w)) with hp | hn
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
  · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    ring

end InitialGap.PrincipalSignedUnfolding20261016
end

/- Consolidated source: InitialGap.PrincipalActualRowEnergyUnfold; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory
open scoped ContDiff BigOperators
namespace InitialGap.PrincipalActualRowEnergyUnfold20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016
open PrincipalHyperbolicDifferential20261016 PrincipalMixedEnergyCovariance20261016
open PrincipalCoreMixedEnergy20261016 PrincipalActualRowDerivative20261016
open PrincipalSignedUnfolding20261016 PrincipalGradientHilbertForm20261016
open PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open Auxiliary.WeakSpectralSmoothing20261016

def seedEnergy (N : ℕ) (f : PrincipalSurface N → ℝ) (ψ : ℂ → ℝ) (w : ℍ) : ℝ :=
  mixedCotangent w (fderiv ℝ (scalarLift N f) (w : ℂ)) (fderiv ℝ ψ (w : ℂ))

lemma mixedCotangent_sum_right (w : ℍ) (L : ℂ →L[ℝ] ℝ)
    {ι : Type*} (s : Finset ι) (K : ι → ℂ →L[ℝ] ℝ) :
    mixedCotangent w L (∑ i ∈ s, K i) = ∑ i ∈ s, mixedCotangent w L (K i) := by
  classical
  simp only [mixedCotangent,ContinuousLinearMap.sum_apply,Finset.mul_sum,mul_add,
    Finset.sum_add_distrib,mul_assoc]

/-- Pointwise original row energy really is the signed periodization of the
compact ambient seed pairing. Only first derivative covariance is used. -/
lemma actual_mixed_row_periodization (N : ℕ) (hN : 3 ≤ N) {R : ℝ} (hR : 0 < R)
    (z : ℍ) (f : PrincipalSurface N → ℝ) (hf : DifferentiableScalar N f)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hactual : ∀ w : ℍ, ψ (w : ℂ) = normalizedSeed R z w) :
    mixedDensity N hN f (kernelRow N R (principalProjection N z)) =
      signedPeriodization N (seedEnergy N f ψ) := by
  funext q
  induction q using Quotient.inductionOn with | h w =>
    obtain ⟨s,hs,hzero⟩ := actual_row_derivative N hR z w ψ hψ hactual
    have he (h : CongruenceSubgroup.Gamma N) :
        seedEnergy N f ψ (h • w) = mixedCotangent w
          (fderiv ℝ (scalarLift N f) (w : ℂ))
          ((fderiv ℝ ψ ((h • w : ℍ) : ℂ)).comp (mobiusDifferential h.val w)) := by
      rw [scalar_differential_covariance N f hf h w]
      exact (mixedCotangent_covariance _ _ h.val w).symm
    have hz (h : CongruenceSubgroup.Gamma N) (hh : h ∉ s) : seedEnergy N f ψ (h • w) = 0 := by
      rw [he h,hzero h hh]
      simp [mixedCotangent]
    change mixedDensity N hN f (kernelRow N R (principalProjection N z)) (principalProjection N w) =
      signedPeriodization N (seedEnergy N f ψ) (principalProjection N w)
    rw [mixedDensity_projection N hN f _ hf
      (kernelRow_smoothScalar N hR _).differentiable,hs,mixedCotangent_sum_right,
      signedPeriodization_projection_of_finite N _ w s hz]
    apply Finset.sum_congr rfl
    intro h hh
    exact (he h).symm

/-- Actual original core energy unfolds through the canonical finite-coset
measure, retaining the central factor exactly as in principal_unfolding. -/
theorem actual_core_row_unfold (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    {R : ℝ} (hR : 0 < R) (z : ℍ) (f : compactSmoothSpace N)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hactual : ∀ w : ℍ, ψ (w : ℂ) = normalizedSeed R z w)
    (hm : Measurable (seedEnergy N f ψ)) (hi : Integrable (seedEnergy N f ψ) halfPlaneArea) :
    energyBilinear N (coreHilbertLift N (scalarCoreEquiv N f))
      (kernelRowTest N hR (principalProjection N z)) =
      ∫ w, seedEnergy N f ψ w ∂halfPlaneArea := by
  change energyBilinear N (coreHilbertLift N (scalarCoreEquiv N f))
    (coreHilbertLift N (scalarCoreEquiv N (kernelRowCore N hR (principalProjection N z)))) = _
  rw [core_energy_integral]
  change (∫ q, mixedDensity N hN.out f (kernelRow N R (principalProjection N z)) q
    ∂principalBundleMeasure N) = _
  rw [actual_mixed_row_periodization N hN.out hR z f f.property.1.differentiable ψ hψ hactual]
  exact (signed_unfolding N _ hm hi).2

#print axioms actual_mixed_row_periodization
#print axioms actual_core_row_unfold
end InitialGap.PrincipalActualRowEnergyUnfold20261016
end

/- Consolidated source: InitialGap.PrincipalAmbientCompactIntegrability; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory Topology
namespace InitialGap.PrincipalAmbientCompactIntegrability20261016
open AnalyticDensity20261016 PositiveKernel20261016 SphericalMultiplier20261016

/-- Absolute ambient integrability follows from actual compact support and the
proved finite-area radial cutoff, without assuming a new Haar measure. -/
theorem continuous_compact_ambient_integrable (f : ℍ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Integrable f halfPlaneArea := by
  have hp : Continuous (pointPair I) := by
    have he : pointPair I = fun w => (Real.cosh (dist I w) - 1) / 2 := funext (pointPair_eq I)
    rw [he]
    fun_prop
  obtain ⟨A,hA⟩ := hc.bddAbove_image hp.continuousOn
  have hi := cutoff_continuous_integrable (le_max_right A 0) I hf
  have he : (fun w => (cutoffSeed (max A 0) I w).toReal * f w) = f := by
    funext w
    by_cases hw : f w = 0
    · simp [hw]
    · have hs : w ∈ tsupport f := subset_closure hw
      have hle : pointPair I w ≤ max A 0 :=
        (hA (Set.mem_image_of_mem _ hs)).trans (le_max_left A 0)
      simp [cutoffSeed,radialSeed,hle]
  rwa [he] at hi

/-- Inverse image of a compact set strictly in the upper domain is compact
under the actual upper-half-plane embedding. -/
lemma compact_upper_preimage (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ {u : ℂ | 0 < u.im}) :
    IsCompact ((fun w : ℍ => (w : ℂ)) ⁻¹' K) := by
  have hc : ContinuousOn (UpperHalfPlane.ofComplex : ℂ → ℍ) K := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    apply UpperHalfPlane.ofComplex.continuousAt
    exact ⟨⟨u,hKU hu⟩,Set.mem_univ _,rfl⟩
  have he : (fun w : ℍ => (w : ℂ)) ⁻¹' K = UpperHalfPlane.ofComplex '' K := by
    ext w
    constructor
    · intro hw
      exact ⟨(w : ℂ),hw,UpperHalfPlane.ofComplex_apply w⟩
    · rintro ⟨u,hu,rfl⟩
      have hco : (UpperHalfPlane.ofComplex u : ℂ) = u := by
        let v : ℍ := ⟨u,hKU hu⟩
        change (UpperHalfPlane.ofComplex (v : ℂ) : ℂ) = (v : ℂ)
        rw [UpperHalfPlane.ofComplex_apply]
      simpa only [Set.mem_preimage,hco] using hu
  rw [he]
  exact hK.image_of_continuousOn hc

end InitialGap.PrincipalAmbientCompactIntegrability20261016
end

/- Consolidated source: InitialGap.PrincipalSeedPairingIntegrability; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory Topology
open scoped ContDiff
namespace InitialGap.PrincipalSeedPairingIntegrability20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalMixedEnergyCovariance20261016 PrincipalActualRowEnergyUnfold20261016
open PrincipalAmbientCompactIntegrability20261016 PrincipalLocalSecondGreen20261016

lemma seedEnergy_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (seedEnergy N f ψ) := by
  have hd (v : ℂ) : Continuous (fun w : ℍ => fderiv ℝ (scalarLift N f) (w : ℂ) v) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (((hf w).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have hp (v : ℂ) : Continuous (fun w : ℍ => fderiv ℝ ψ (w : ℂ) v) :=
    (coordinateDeriv_smooth v ψ hψ).continuous.comp UpperHalfPlane.continuous_coe
  exact (UpperHalfPlane.continuous_im.pow 2).mul
    (((hd 1).mul (hp 1)).add ((hd Complex.I).mul (hp Complex.I)))

lemma seedEnergy_compact (N : ℕ) (f : PrincipalSurface N → ℝ) (ψ : ℂ → ℝ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im}) :
    HasCompactSupport (seedEnergy N f ψ) := by
  have hK := compact_upper_preimage (tsupport ψ) hcψ hsψ
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro w hw
  by_contra hn
  have hz : fderiv ℝ ψ (w : ℂ) = 0 := (HasFDerivAt.of_notMem_tsupport ℝ hn).fderiv
  exact hw (by simp [seedEnergy,mixedCotangent,hz])

lemma seedEnergy_integrable (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im}) :
    Integrable (seedEnergy N f ψ) halfPlaneArea :=
  continuous_compact_ambient_integrable _ (seedEnergy_continuous N f hf ψ hψ)
    (seedEnergy_compact N f ψ hcψ hsψ)

/-- Literal positive classical seed expression; it is defined by actual
coordinate derivatives, independently of every energy pairing. -/
def seedLaplacian (ψ : ℂ → ℝ) (w : ℍ) : ℝ :=
  w.im ^ 2 * positiveCoordinateTrace ψ (w : ℂ)

lemma seedLaplacian_continuous (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (seedLaplacian ψ) := by
  have hd (v : ℂ) := (coordinateDeriv_smooth v _ (coordinateDeriv_smooth v ψ hψ)).continuous.comp
    UpperHalfPlane.continuous_coe
  exact (UpperHalfPlane.continuous_im.pow 2).mul ((hd 1).add (hd Complex.I)).neg

lemma seedLaplacian_compact (ψ : ℂ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im}) : HasCompactSupport (seedLaplacian ψ) := by
  have hK := compact_upper_preimage (tsupport ψ) hcψ hsψ
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro w hw
  by_contra hn
  have hz : positiveCoordinateTrace ψ (w : ℂ) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (positiveCoordinateTrace_tsupport ψ h))
  exact hw (by simp [seedLaplacian,hz])

#print axioms seedEnergy_integrable
#print axioms seedLaplacian_compact
end InitialGap.PrincipalSeedPairingIntegrability20261016
end

/- Consolidated source: InitialGap.PrincipalAmbientTraceGreen; standalone draft retained. -/

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ContDiff
namespace InitialGap.PrincipalAmbientTraceGreen20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalAmbientCompactGreen20261016 PrincipalLocalSecondGreen20261016
open PrincipalLiftedClassicalLaplacian20261016

lemma upper_test_product_smooth (φ F : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsφ : tsupport φ ⊆ {u : ℂ | 0 < u.im})
    (hF : ∀ u : ℂ, 0 < u.im → ContDiffAt ℝ ∞ F u) :
    ContDiff ℝ ∞ (fun u => φ u * F u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ tsupport φ
  · exact hφ.contDiffAt.mul (hF u (hsφ hu))
  · have he : (fun u => φ u * F u) =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu] with v hv
      simp [hv]
    exact contDiffAt_const.congr_of_eventuallyEq he

lemma upper_test_product_integrable (φ F : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ {u : ℂ | 0 < u.im})
    (hF : ∀ u : ℂ, 0 < u.im → ContDiffAt ℝ ∞ F u) :
    Integrable (fun u => φ u * F u) :=
  (upper_test_product_smooth φ F hφ hsφ hF).continuous.integrable_of_hasCompactSupport
    hcφ.mul_right

/-- Full compact upper-plane trace IBP for the actual original smooth scalar
lift. The compact seed may span arbitrarily many quotient charts. -/
theorem ambient_trace_green (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im}) :
    (∫ u : ℂ, coordinateDeriv 1 ψ u * coordinateDeriv 1 (scalarLift N f) u +
      coordinateDeriv Complex.I ψ u * coordinateDeriv Complex.I (scalarLift N f) u) =
    ∫ u : ℂ, positiveCoordinateTrace ψ u * scalarLift N f u := by
  have hi (v : ℂ) : Integrable (fun u =>
      coordinateDeriv v ψ u * coordinateDeriv v (scalarLift N f) u) := by
    apply upper_test_product_integrable _ _ (coordinateDeriv_smooth v ψ hψ)
      (coordinateDeriv_compact v ψ hcψ) ((coordinateDeriv_tsupport v ψ).trans hsψ)
    intro u hu
    exact coordinateDeriv_smoothAt v _ u (hf ⟨u,hu⟩)
  have hj (v : ℂ) : Integrable (fun u =>
      coordinateDeriv v (coordinateDeriv v ψ) u * scalarLift N f u) := by
    apply upper_test_product_integrable _ _
      (coordinateDeriv_smooth v _ (coordinateDeriv_smooth v ψ hψ))
      (coordinateDeriv_compact v _ (coordinateDeriv_compact v ψ hcψ))
      ((coordinateDeriv_tsupport v _).trans ((coordinateDeriv_tsupport v ψ).trans hsψ))
    intro u hu
    exact hf ⟨u,hu⟩
  rw [integral_add (hi 1) (hi Complex.I),
    ambient_directional_green N f hf (coordinateDeriv 1 ψ) (coordinateDeriv_smooth 1 ψ hψ)
      (coordinateDeriv_compact 1 ψ hcψ) ((coordinateDeriv_tsupport 1 ψ).trans hsψ) 1,
    ambient_directional_green N f hf (coordinateDeriv Complex.I ψ)
      (coordinateDeriv_smooth Complex.I ψ hψ) (coordinateDeriv_compact Complex.I ψ hcψ)
      ((coordinateDeriv_tsupport Complex.I ψ).trans hsψ) Complex.I]
  symm
  calc
    _ = ∫ u : ℂ, -(coordinateDeriv 1 (coordinateDeriv 1 ψ) u * scalarLift N f u +
        coordinateDeriv Complex.I (coordinateDeriv Complex.I ψ) u * scalarLift N f u) := by
      congr 1
      funext u
      unfold positiveCoordinateTrace
      ring
    _ = _ := by rw [integral_neg,integral_add (hj 1) (hj Complex.I)]; ring

#print axioms ambient_trace_green
end InitialGap.PrincipalAmbientTraceGreen20261016
end

/- Consolidated source: InitialGap.PrincipalAmbientAreaCancellation; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory
open scoped ENNReal
namespace InitialGap.PrincipalAmbientAreaCancellation20261016
open AnalyticDensity20261016

/-- Exact full ambient area cancellation for an upper-supported Euclidean
integrand, using the original comap-defined halfPlaneArea. -/
lemma ambient_area_cancellation (F : ℂ → ℝ)
    (hF : ∀ u : ℂ, ¬ 0 < u.im → F u = 0) :
    (∫ w : ℍ, w.im ^ 2 * F (w : ℂ) ∂halfPlaneArea) = ∫ u : ℂ, F u := by
  have hrange : Set.range (fun w : ℍ => (w : ℂ)) = {u : ℂ | 0 < u.im} := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      exact w.im_pos
    · intro hu
      exact ⟨⟨u,hu⟩,rfl⟩
  have hU : MeasurableSet {u : ℂ | 0 < u.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hm : Measurable areaWeight := by unfold areaWeight; fun_prop
  calc
    _ = ∫ u : ℂ, u.im ^ 2 * F u ∂Measure.map (fun w : ℍ => (w : ℂ)) halfPlaneArea :=
      (halfPlane_embedding.integral_map _).symm
    _ = ∫ u : ℂ in {u : ℂ | 0 < u.im}, u.im ^ 2 * F u
        ∂(volume.withDensity areaWeight) := by
      rw [halfPlaneArea,halfPlane_embedding.map_comap,hrange]
    _ = ∫ u : ℂ in {u : ℂ | 0 < u.im}, (1 / u.im ^ 2) * (u.im ^ 2 * F u) := by
      rw [restrict_withDensity hU,
        integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards with u
      simp only [areaWeight,smul_eq_mul]
      rw [ENNReal.toReal_ofReal (by positivity)]
    _ = ∫ u : ℂ in {u : ℂ | 0 < u.im}, F u := by
      apply setIntegral_congr_fun hU
      intro u hu
      have hy : u.im ≠ 0 := (show 0 < u.im from hu).ne'
      field_simp
    _ = ∫ u : ℂ, F u :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => hF u hu)

#print axioms ambient_area_cancellation
end InitialGap.PrincipalAmbientAreaCancellation20261016
end

/- Consolidated source: InitialGap.PrincipalAmbientSeedGreen; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory
open scoped ContDiff
namespace InitialGap.PrincipalAmbientSeedGreen20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalLocalSecondGreen20261016 PrincipalMixedEnergyCovariance20261016
open PrincipalAmbientTraceGreen20261016 PrincipalAmbientAreaCancellation20261016

/-- Genuine full ambient compact-seed Green formula, with the original area
and positive -y² trace convention. There is no Green or Laplace premise. -/
theorem ambient_seed_green (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im}) :
    (∫ w : ℍ, mixedCotangent w (fderiv ℝ (scalarLift N f) (w : ℂ))
      (fderiv ℝ ψ (w : ℂ)) ∂halfPlaneArea) =
    ∫ w : ℍ, f (principalProjection N w) *
      (w.im ^ 2 * positiveCoordinateTrace ψ (w : ℂ)) ∂halfPlaneArea := by
  let F : ℂ → ℝ := fun u => coordinateDeriv 1 ψ u * coordinateDeriv 1 (scalarLift N f) u +
    coordinateDeriv Complex.I ψ u * coordinateDeriv Complex.I (scalarLift N f) u
  let G : ℂ → ℝ := fun u => positiveCoordinateTrace ψ u * scalarLift N f u
  have hF : ∀ u : ℂ, ¬ 0 < u.im → F u = 0 := by
    intro u hu
    have hz (v : ℂ) : coordinateDeriv v ψ u = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hu (hsψ (coordinateDeriv_tsupport v ψ h))
    simp [F,hz]
  have hG : ∀ u : ℂ, ¬ 0 < u.im → G u = 0 := by
    intro u hu
    have hz : positiveCoordinateTrace ψ u = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hu (hsψ (positiveCoordinateTrace_tsupport ψ h))
    simp [G,hz]
  calc
    _ = ∫ w : ℍ, w.im ^ 2 * F (w : ℂ) ∂halfPlaneArea := by
      congr 1
      funext w
      unfold mixedCotangent F coordinateDeriv
      ring
    _ = ∫ u : ℂ, F u := ambient_area_cancellation F hF
    _ = ∫ u : ℂ, G u := ambient_trace_green N f hf ψ hψ hcψ hsψ
    _ = ∫ w : ℍ, w.im ^ 2 * G (w : ℂ) ∂halfPlaneArea :=
      (ambient_area_cancellation G hG).symm
    _ = _ := by
      congr 1
      funext w
      simp only [G,scalarLift,UpperHalfPlane.ofComplex_apply]
      ring

#print axioms ambient_seed_green
end InitialGap.PrincipalAmbientSeedGreen20261016
end

/- Consolidated source: InitialGap.PrincipalActualCoreRowGreen; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory
open scoped ContDiff
namespace InitialGap.PrincipalActualCoreRowGreen20261016
open AnalyticDensity20261016 PrincipalGradientOperator20261016
open PrincipalGradientHilbertForm20261016 PrincipalL2GradientDomain20261016
open PrincipalActualRowEnergyUnfold20261016 PrincipalSeedPairingIntegrability20261016
open PrincipalAmbientSeedGreen20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- Actual canonical periodized-row Green on the original smooth core.
All energy unfolding and ambient compact-seed IBP premises are discharged. -/
theorem actual_core_row_green (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    {R : ℝ} (hR : 0 < R) (z : ℍ) (f : compactSmoothSpace N)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im})
    (hactual : ∀ w : ℍ, ψ (w : ℂ) = normalizedSeed R z w) :
    energyBilinear N (coreHilbertLift N (scalarCoreEquiv N f))
      (kernelRowTest N hR (principalProjection N z)) =
    ∫ w : ℍ, f.val (principalProjection N w) * seedLaplacian ψ w ∂halfPlaneArea := by
  rw [actual_core_row_unfold N hR z f ψ hψ hactual
    (seedEnergy_continuous N f f.property.1 ψ hψ).measurable
    (seedEnergy_integrable N f f.property.1 ψ hψ hcψ hsψ)]
  exact ambient_seed_green N f f.property.1 ψ hψ hcψ hsψ

#print axioms actual_core_row_green
end InitialGap.PrincipalActualCoreRowGreen20261016
end

/- Consolidated source: InitialGap.PrincipalCompactSeedPeriodization; standalone draft retained. -/

noncomputable section
open MeasureTheory UpperHalfPlane Topology
open scoped ENNReal BigOperators
namespace InitialGap.PrincipalCompactSeedPeriodization20261016
open AnalyticDensity20261016 PrincipalSignedUnfolding20261016
open PrincipalLocalHomeomorphism20261016 PrincipalProperAction20261016

/-- The real finite principal periodization of an arbitrary compact ambient seed. -/
def realPeriodization (N : ℕ) (f : ℍ → ℝ) : PrincipalSurface N → ℝ :=
  Quotient.lift (fun w => ∑ᶠ h : CongruenceSubgroup.Gamma N, f (h • w)) (by
    intro z w hzw
    obtain ⟨g,hg⟩ := hzw
    rw [← hg]
    simp only [← mul_smul]
    exact finsum_comp_equiv (f := fun h : CongruenceSubgroup.Gamma N => f (h • w))
      (Equiv.mulRight g))

@[simp] lemma realPeriodization_projection (N : ℕ) (f : ℍ → ℝ) (w : ℍ) :
    realPeriodization N f (principalProjection N w) =
      ∑ᶠ h : CongruenceSubgroup.Gamma N, f (h • w) := rfl

lemma compact_seed_orbit_finite (N : ℕ) (f : ℍ → ℝ) (hf : HasCompactSupport f) (w : ℍ) :
    (Function.support (fun h : CongruenceSubgroup.Gamma N => f (h • w))).Finite := by
  exact (GraphInterpolation.finite_orbit_support f hf w).preimage
    Subtype.val_injective.injOn

lemma realPeriodization_eq_signed (N : ℕ) (f : ℍ → ℝ) (hf : HasCompactSupport f) :
    realPeriodization N f = signedPeriodization N f := by
  classical
  funext q
  induction q using Quotient.inductionOn with | h w =>
    let hs := compact_seed_orbit_finite N f hf w
    let s := hs.toFinset
    have hz : ∀ h ∉ s, f (h • w) = 0 := by
      intro h hh
      have hn : h ∉ Function.support (fun h : CongruenceSubgroup.Gamma N => f (h • w)) := by
        simpa only [s, Set.Finite.mem_toFinset] using hh
      exact not_not.mp hn
    change realPeriodization N f (principalProjection N w) = signedPeriodization N f (principalProjection N w)
    rw [signedPeriodization_projection_of_finite N f w s hz,
      realPeriodization_projection]
    exact finsum_eq_sum_of_support_subset _ (by
      intro h hh
      exact (hs.mem_toFinset).2 hh)

lemma realPeriodization_continuous (N : ℕ) (f : ℍ → ℝ) (hm : Continuous f)
    (hf : HasCompactSupport f) : Continuous (realPeriodization N f) := by
  apply (principalProjection_openQuotient N).isQuotientMap.continuous_iff.mpr
  change Continuous (fun w : ℍ => ∑ᶠ h : CongruenceSubgroup.Gamma N, f (h • w))
  apply continuous_finsum _
    ((GraphInterpolation.locallyFinite_orbit_support f hf).comp_injective Subtype.val_injective)
  intro h
  exact hm.comp (Isometry.of_dist_eq
    (InitialGap.PositiveKernel20261016.integral_dist_invariant h.val)).continuous

lemma realPeriodization_support (N : ℕ) (f : ℍ → ℝ) :
    Function.support (realPeriodization N f) ⊆ principalProjection N '' tsupport f := by
  intro q hq
  induction q using Quotient.inductionOn with | h w =>
    have hex : ∃ h : CongruenceSubgroup.Gamma N, f (h • w) ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hq
      change realPeriodization N f (principalProjection N w) = 0
      rw [realPeriodization_projection]
      simp only [hn, finsum_zero]
    obtain ⟨h,hh⟩ := hex
    exact ⟨h • w, subset_closure hh, principalProjection_smul N h w⟩

lemma realPeriodization_compact (N : ℕ) (f : ℍ → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (realPeriodization N f) := by
  letI : T2Space (PrincipalSurface N) := principalSurface_t2 N
  have hc := hf.image (principalProjection_openQuotient N).continuous
  apply hc.of_isClosed_subset isClosed_closure
  exact closure_minimal (realPeriodization_support N f) hc.isClosed

/-- Canonical L2 membership is derived from actual compact seed geometry. -/
lemma realPeriodization_memLp (N : ℕ) [NeZero N] (f : ℍ → ℝ)
    (hm : Continuous f) (hf : HasCompactSupport f) :
    MemLp (realPeriodization N f) 2 (principalBundleMeasure N) := by
  letI : BorelSpace (PrincipalSurface N) :=
    PrincipalChartMeasure20261016.principalSurface_borelSpace N
  exact (realPeriodization_continuous N f hm hf).memLp_of_hasCompactSupport
    (realPeriodization_compact N f hf)

/-- Signed unfolding with actual compact periodization as the literal integrand. -/
lemma realPeriodization_integral (N : ℕ) [NeZero N] (f : ℍ → ℝ)
    (hm : Measurable f) (hf : HasCompactSupport f) (hi : Integrable f halfPlaneArea) :
    (∫ q, realPeriodization N f q ∂principalBundleMeasure N) = ∫ w, f w ∂halfPlaneArea := by
  rw [realPeriodization_eq_signed N f hf]
  exact (signed_unfolding N f hm hi).2

#print axioms realPeriodization_memLp
#print axioms realPeriodization_integral
end InitialGap.PrincipalCompactSeedPeriodization20261016
end

/- Consolidated source: InitialGap.PrincipalSeedPushforward; standalone draft retained. -/

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace InitialGap.PrincipalSeedPushforward20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016

/-- Weighted unfolding of a completely arbitrary nonnegative measurable seed.
There is no kernel symmetry, radiality, or convergence hypothesis. -/
lemma seed_weighted_unfolding (N : ℕ) [NeZero N] (f : ℍ → ℝ≥0∞)
    (hf : Measurable f) (F : PrincipalSurface N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, quotientPeriodization N f q * F q ∂principalBundleMeasure N) =
      ∫⁻ w, f w * F (principalProjection N w) ∂halfPlaneArea := by
  have he : (fun q => quotientPeriodization N f q * F q) =
      quotientPeriodization N (fun w => f w * F (principalProjection N w)) := by
    funext q
    induction q using Quotient.inductionOn with | h w =>
      change (∑' h : CongruenceSubgroup.Gamma N, f (h • w)) * F (principalProjection N w) =
        ∑' h : CongruenceSubgroup.Gamma N, f (h • w) * F (principalProjection N (h • w))
      simp_rw [principalProjection_smul]
      exact ENNReal.tsum_mul_right.symm
  rw [he]
  exact principal_unfolding N _ (hf.mul (hF.comp (principalProjection_measurable N)))

/-- The canonical principal measure is the true pushforward of every weighted
ambient seed measure after periodization, including its central normalization. -/
lemma seed_weighted_projection (N : ℕ) [NeZero N] (f : ℍ → ℝ≥0∞)
    (hf : Measurable f) :
    Measure.map (principalProjection N) (halfPlaneArea.withDensity f) =
      (principalBundleMeasure N).withDensity (quotientPeriodization N f) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (principalProjection_measurable N)]
  trans ∫⁻ w, f w * F (principalProjection N w) ∂halfPlaneArea
  · exact lintegral_withDensity_eq_lintegral_mul _ hf
      (hF.comp (principalProjection_measurable N))
  rw [lintegral_withDensity_eq_lintegral_mul _
    (quotientPeriodization_measurable N f hf) hF]
  exact (seed_weighted_unfolding N f hf F hF).symm

#print axioms seed_weighted_projection
end InitialGap.PrincipalSeedPushforward20261016
end

/- Consolidated source: InitialGap.PrincipalWeightedCompactSeed; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory Topology
open scoped ENNReal BigOperators
namespace InitialGap.PrincipalWeightedCompactSeed20261016
open AnalyticDensity20261016 CanonicalUnfolding20261016
open PrincipalCompactSeedPeriodization20261016 PrincipalSeedPushforward20261016

lemma realPeriodization_nonneg (N : ℕ) (f : ℍ → ℝ) (hf : ∀ w, 0 ≤ f w)
    (q : PrincipalSurface N) : 0 ≤ realPeriodization N f q := by
  induction q using Quotient.inductionOn with | h w =>
    exact finsum_nonneg (fun h => hf (h • w))

lemma nonnegative_periodization (N : ℕ) (f : ℍ → ℝ) (hc : HasCompactSupport f)
    (hf : ∀ w, 0 ≤ f w) :
    quotientPeriodization N (fun w => ENNReal.ofReal (f w)) =
      (fun q => ENNReal.ofReal (realPeriodization N f q)) := by
  classical
  funext q
  induction q using Quotient.inductionOn with | h w =>
    let hs := compact_seed_orbit_finite N f hc w
    let s := hs.toFinset
    have hz : ∀ h ∉ s, f (h • w) = 0 := by
      intro h hh
      by_contra hn
      exact hh ((hs.mem_toFinset).2 hn)
    change quotientPeriodization N (fun w => ENNReal.ofReal (f w)) (principalProjection N w) =
      ENNReal.ofReal (realPeriodization N f (principalProjection N w))
    rw [quotientPeriodization_projection,realPeriodization_projection]
    unfold principalPeriodization
    rw [tsum_eq_sum (s := s) (fun h hh => by
        change ENNReal.ofReal (f (h • w)) = 0
        rw [hz h hh,ENNReal.ofReal_zero]),
      finsum_eq_sum_of_support_subset (s := s) _ (by
        intro h hh
        by_contra hn
        exact hh (hz h hn)),ENNReal.ofReal_sum_of_nonneg (fun h hh => hf (h • w))]

lemma realPeriodization_weighted (N : ℕ) (f : ℍ → ℝ) (F : PrincipalSurface N → ℝ) :
    realPeriodization N (fun w => f w * F (principalProjection N w)) =
      (fun q => realPeriodization N f q * F q) := by
  funext q
  induction q using Quotient.inductionOn with | h w =>
    change (∑ᶠ h : CongruenceSubgroup.Gamma N, f (h • w) * F (principalProjection N (h • w))) =
      (∑ᶠ h : CongruenceSubgroup.Gamma N, f (h • w)) * F (principalProjection N w)
    simp_rw [principalProjection_smul]
    rw [← finsum_mul]

/-- Cauchy--Schwarz on the actual quotient and nonnegative canonical unfolding
prove absolute ambient integrability of every original L2 pairing with a
continuous compact seed. No local-lift integrability premise is supplied. -/
lemma weighted_seed_integrable (N : ℕ) [NeZero N] (f : ℍ → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (F : PrincipalSurface N → ℝ) (hF : StronglyMeasurable F)
    (hF2 : MemLp F 2 (principalBundleMeasure N)) :
    Integrable (fun w => f w * F (principalProjection N w)) halfPlaneArea := by
  let a : ℍ → ℝ := fun w => |f w|
  have ha : Continuous a := hf.abs
  have hca : HasCompactSupport a := hc.abs
  have hqa := realPeriodization_memLp N a ha hca
  have hFnorm : MemLp (fun q => |F q|) 2 (principalBundleMeasure N) := by
    simpa only [Real.norm_eq_abs] using hF2.norm
  have hprod : Integrable (fun q => realPeriodization N a q * |F q|)
      (principalBundleMeasure N) := hqa.integrable_mul hFnorm
  have hnn : ∀ q, 0 ≤ realPeriodization N a q * |F q| :=
    fun q => mul_nonneg (realPeriodization_nonneg N a (fun w => abs_nonneg (f w)) q) (abs_nonneg _)
  have hfin : (∫⁻ q, ENNReal.ofReal (realPeriodization N a q * |F q|)
      ∂principalBundleMeasure N) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).1 hprod.hasFiniteIntegral
  have hunfold := seed_weighted_unfolding N (fun w => ENNReal.ofReal (a w))
    ha.measurable.ennreal_ofReal (fun q => ENNReal.ofReal |F q|)
    (by simpa only [Real.norm_eq_abs] using hF.measurable.norm.ennreal_ofReal)
  rw [nonnegative_periodization N a hca (fun w => abs_nonneg (f w))] at hunfold
  have heq : (∫⁻ w, ENNReal.ofReal ‖f w * F (principalProjection N w)‖ ∂halfPlaneArea) =
      ∫⁻ q, ENNReal.ofReal (realPeriodization N a q * |F q|) ∂principalBundleMeasure N := by
    calc
      _ = ∫⁻ w, ENNReal.ofReal (a w) * ENNReal.ofReal |F (principalProjection N w)|
          ∂halfPlaneArea := by
        apply lintegral_congr
        intro w
        rw [Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg (f w))]
      _ = _ := by
        rw [← hunfold]
        apply lintegral_congr
        intro q
        exact (ENNReal.ofReal_mul (realPeriodization_nonneg N a (fun w => abs_nonneg (f w)) q)).symm
  refine ⟨(hf.measurable.mul (hF.measurable.comp (principalProjection_measurable N))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm,heq]
  exact hfin

/-- Genuine signed weighted unfolding for every actual original quotient L2
function. All absolute integrability and canonical normalization are derived. -/
theorem weighted_compact_seed_unfold (N : ℕ) [NeZero N] (f : ℍ → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (F : PrincipalSurface N → ℝ) (hF : StronglyMeasurable F)
    (hF2 : MemLp F 2 (principalBundleMeasure N)) :
    (∫ q, realPeriodization N f q * F q ∂principalBundleMeasure N) =
      ∫ w, f w * F (principalProjection N w) ∂halfPlaneArea := by
  have hi := weighted_seed_integrable N f hf hc F hF hF2
  have hm := hf.measurable.mul (hF.measurable.comp (principalProjection_measurable N))
  have hcp : HasCompactSupport (fun w => f w * F (principalProjection N w)) := hc.mul_right
  rw [← realPeriodization_weighted]
  exact realPeriodization_integral N _ hm hcp hi

#print axioms weighted_compact_seed_unfold
end InitialGap.PrincipalWeightedCompactSeed20261016
end

/- Consolidated source: InitialGap.PrincipalEnergyCoreExtension; standalone draft retained. -/

noncomputable section
open MeasureTheory Topology
namespace InitialGap.PrincipalEnergyCoreExtension20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016 PrincipalClosedGradient20261016
open PrincipalL2GradientDomain20261016

/-- Equality of an energy row and a genuine scalar L2 pairing extends from the
original core in its graph norm. The scalar row remains an actual L2 vector;
no classical Laplacian is defined using this extension. -/
theorem energy_scalar_extend (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (v : HilbertDomain N) (a : ScalarL2 N)
    (hcore : ∀ u : scalarL2Core N,
      energyBilinear N (coreHilbertLift N u) v =
        inner ℝ (scalarInclusion N (coreHilbertLift N u)) a) :
    ∀ x : HilbertDomain N,
      energyBilinear N x v = inner ℝ (scalarInclusion N x) a := by
  have he := (coreHilbertLift_denseRange N).equalizer
    ((energyBilinear_continuous N).comp (continuous_id.prodMk continuous_const))
    ((scalarInclusion N).continuous.inner continuous_const)
    (funext hcore)
  exact congrFun he

#print axioms energy_scalar_extend
end InitialGap.PrincipalEnergyCoreExtension20261016
end

/- Consolidated source: InitialGap.PrincipalActualHGRowGreen; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory Topology
open scoped ContDiff
namespace InitialGap.PrincipalActualHGRowGreen20261016
open AnalyticDensity20261016 PrincipalClosedGradient20261016 PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open PrincipalGradientHilbertForm20261016 PrincipalEnergyCoreExtension20261016
open PrincipalCompactSeedPeriodization20261016 PrincipalWeightedCompactSeed20261016
open PrincipalSeedPairingIntegrability20261016 PrincipalActualCoreRowGreen20261016
open PrincipalActualSeedTest20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- A genuine L2 vector constructed from the classical compact ambient seed. -/
def compactSeedRowL2 (N : ℕ) [NeZero N] (ρ : ℍ → ℝ)
    (hρ : Continuous ρ) (hcρ : HasCompactSupport ρ) : ScalarL2 N :=
  (realPeriodization_memLp N ρ hρ hcρ).toLp (realPeriodization N ρ)

lemma scalar_seed_pairing (N : ℕ) [NeZero N] (ρ : ℍ → ℝ)
    (hρ : Continuous ρ) (hcρ : HasCompactSupport ρ) (F : ScalarL2 N) :
    inner ℝ F (compactSeedRowL2 N ρ hρ hcρ) =
      ∫ w, F (principalProjection N w) * ρ w ∂halfPlaneArea := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  calc
    _ = ∫ q, realPeriodization N ρ q * F q ∂principalBundleMeasure N := by
      apply integral_congr_ae
      filter_upwards [(realPeriodization_memLp N ρ hρ hcρ).coeFn_toLp] with q hq
      rw [show compactSeedRowL2 N ρ hρ hcρ q = realPeriodization N ρ q from hq]
    _ = ∫ w, ρ w * F (principalProjection N w) ∂halfPlaneArea :=
      weighted_compact_seed_unfold N ρ hρ hcρ F (Lp.stronglyMeasurable F) (Lp.memLp F)
    _ = _ := by congr 1; funext w; ring

lemma smooth_core_seed_pairing (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (ρ : ℍ → ℝ) (hρ : Continuous ρ) (hcρ : HasCompactSupport ρ)
    (f : compactSmoothSpace N) :
    inner ℝ (scalarInclusion N (coreHilbertLift N (scalarCoreEquiv N f)))
      (compactSeedRowL2 N ρ hρ hcρ) =
      ∫ w, f.val (principalProjection N w) * ρ w ∂halfPlaneArea := by
  letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
  change inner ℝ (scalarOperator N f) (compactSeedRowL2 N ρ hρ hcρ) = _
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  have hf := smoothScalar_continuous N f f.property.1
  have hf2 : MemLp (f : PrincipalSurface N → ℝ) 2 (principalBundleMeasure N) := by
    letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
    exact hf.memLp_of_hasCompactSupport f.property.2
  calc
    _ = ∫ q, realPeriodization N ρ q * f.val q ∂principalBundleMeasure N := by
      apply integral_congr_ae
      filter_upwards [(realPeriodization_memLp N ρ hρ hcρ).coeFn_toLp,scalarOperator_ae N f]
        with q hq hfq
      rw [show compactSeedRowL2 N ρ hρ hcρ q = realPeriodization N ρ q from hq,hfq]
    _ = ∫ w, ρ w * f.val (principalProjection N w) ∂halfPlaneArea :=
      weighted_compact_seed_unfold N ρ hρ hcρ f hf.stronglyMeasurable hf2
    _ = _ := by congr 1; funext w; ring

/-- Global actual periodized radial row Green for EVERY original HG element.
The proof unfolds the real energy, performs compact-seed IBP, constructs the
classical seed row in actual L2, and extends by the original graph-core density. -/
theorem actual_HG_row_green_with_seed_test (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) {R : ℝ} (hR : 0 < R) (z : ℍ)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ {u : ℂ | 0 < u.im})
    (hactual : ∀ w : ℍ, ψ (w : ℂ) = normalizedSeed R z w) :
    energyBilinear N x (kernelRowTest N hR (principalProjection N z)) =
      ∫ w, (scalarInclusion N x) (principalProjection N w) * seedLaplacian ψ w ∂halfPlaneArea := by
  let ρ := seedLaplacian ψ
  have hρ := seedLaplacian_continuous ψ hψ
  have hcρ := seedLaplacian_compact ψ hcψ hsψ
  let a := compactSeedRowL2 N ρ hρ hcρ
  have hcore : ∀ u : scalarL2Core N,
      energyBilinear N (coreHilbertLift N u) (kernelRowTest N hR (principalProjection N z)) =
        inner ℝ (scalarInclusion N (coreHilbertLift N u)) a := by
    intro u
    obtain ⟨f,rfl⟩ := (scalarCoreEquiv N).surjective u
    rw [actual_core_row_green N hR z f ψ hψ hcψ hsψ hactual]
    exact (smooth_core_seed_pairing N ρ hρ hcρ f).symm
  rw [energy_scalar_extend N _ a hcore x]
  exact scalar_seed_pairing N ρ hρ hcρ (scalarInclusion N x)

/-- The compact test required in actual_HG_row_green_with_seed_test is itself
constructed for the actual normalized seed, never supplied as a Green premise. -/
theorem actual_HG_row_green_exists (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) {R : ℝ} (hR : 0 < R) (z : ℍ) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ {u : ℂ | 0 < u.im} ∧
      (∀ w : ℍ, ψ (w : ℂ) = normalizedSeed R z w) ∧
      energyBilinear N x (kernelRowTest N hR (principalProjection N z)) =
        ∫ w, (scalarInclusion N x) (principalProjection N w) * seedLaplacian ψ w ∂halfPlaneArea := by
  obtain ⟨ψ,hψ,hcψ,hsψ,hactual⟩ := exists_actual_seed_test hR z
  exact ⟨ψ,hψ,hcψ,hsψ,hactual,
    actual_HG_row_green_with_seed_test N x hR z ψ hψ hcψ hsψ hactual⟩

#print axioms actual_HG_row_green_exists
end InitialGap.PrincipalActualHGRowGreen20261016
end

/- Consolidated source: InitialGap.PrincipalActualPeriodizedRowGreen; standalone draft retained. -/

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter
namespace InitialGap.PrincipalActualPeriodizedRowGreen20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open PrincipalActualHGRowGreen20261016 PrincipalSeedPairingIntegrability20261016
open PrincipalClassicalCoordinateTrace20261016 SphericalMultiplier20261016
open Auxiliary.WeakSpectralSmoothing20261016

/-- The primary coordinate Laplacian depends only on the actual upper-domain
function, even when total formulas differ below the real axis. -/
lemma primary_laplacian_congr_upper (F G : ℝ × ℝ → ℝ)
    (he : ∀ p : ℝ × ℝ, 0 < p.2 → F p = G p) (w : ℍ) :
    hyperbolicLaplacian F w = hyperbolicLaplacian G w := by
  have hxx : partialXX F (w.re,w.im) = partialXX G (w.re,w.im) := by
    have hh : (fun x : ℝ => F (x,w.im)) = (fun x : ℝ => G (x,w.im)) :=
      funext (fun x => he (x,w.im) w.im_pos)
    unfold partialXX
    rw [hh]
  have hyy : partialYY F (w.re,w.im) = partialYY G (w.re,w.im) := by
    have hv : (fun y : ℝ => F (w.re,y)) =ᶠ[𝓝 w.im] (fun y : ℝ => G (w.re,y)) := by
      filter_upwards [eventually_gt_nhds w.im_pos] with y hy
      exact he (w.re,y) hy
    exact hv.deriv.deriv_eq
  rw [hyperbolicLaplacian,hyperbolicLaplacian,hxx,hyy]

/-- Actual original normalized seed in the primary real coordinates, with its
original center-dependent ambient mass integral. -/
def actualNormalizedSeedCoordinates (R : ℝ) (z : ℍ) (p : ℝ × ℝ) : ℝ :=
  ambientSeed R z p / (∫ v, smoothSeed R z v ∂halfPlaneArea)

/-- Global Green for the ACTUAL compact smooth periodized radial row and EVERY
original HG element, with the literal primary classical Laplacian of the actual
normalized seed. No Green, Laplace descent, or regularity certificate is assumed. -/
theorem actual_periodized_row_global_green (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) {R : ℝ} (hR : 0 < R) (z : ℍ) :
    energyBilinear N x (kernelRowTest N hR (principalProjection N z)) =
      ∫ w : ℍ, (scalarInclusion N x) (principalProjection N w) *
        hyperbolicLaplacian (actualNormalizedSeedCoordinates R z) w ∂halfPlaneArea := by
  obtain ⟨ψ,hψ,hcψ,hsψ,hactual,hgreen⟩ := actual_HG_row_green_exists N x hR z
  rw [hgreen]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  apply congrArg (fun t : ℝ => (scalarInclusion N x) (principalProjection N w) * t)
  have he : ∀ p : ℝ × ℝ, 0 < p.2 →
      realCoordinates ψ p = actualNormalizedSeedCoordinates R z p := by
    intro p hp
    let v : ℍ := ⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,by simpa using hp⟩
    calc
      realCoordinates ψ p = ψ (v : ℂ) := rfl
      _ = normalizedSeed R z v := hactual v
      _ = ambientSeed R z (v.re,v.im) / (∫ u, smoothSeed R z u ∂halfPlaneArea) := by
        rw [ambientSeed_actual]
        rfl
      _ = actualNormalizedSeedCoordinates R z p := by
        have hr : v.re = p.1 := by
          change ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re = p.1
          simp
        have hi : v.im = p.2 := by
          change ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2
          simp
        rw [hr,hi]
        rfl
  calc
    seedLaplacian ψ w = hyperbolicLaplacian (realCoordinates ψ) w :=
      (primary_hyperbolicLaplacian_eq_trace ψ hψ w).symm
    _ = _ := primary_laplacian_congr_upper _ _ he w

#print axioms actual_periodized_row_global_green
end InitialGap.PrincipalActualPeriodizedRowGreen20261016
end
