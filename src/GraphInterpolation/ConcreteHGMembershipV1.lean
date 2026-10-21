import GraphInterpolation.ConcreteRatioFDProfileV1
import InitialGap.PrincipalGradientHilbertForm

/-!
# Membership of the actual normalized candidate in the original HG core

SOURCE_NOT_COMPILED. The wide actual seed rho_(2Y) and the actual ratio cutoff
produce the unchanged original quotient function. Its real scalar smoothness
is proved in the actual upper-half-plane coordinates. Compact support is
proved using the finite FULL integral-group coset bundle, not a compactness
certificate. The original scalar L2 embedding and core Hilbert lift are then
used without changing their measure or domain. No quantitative norm or energy
comparison, averaging identity, spectral estimate, or uniform gap is asserted.
-/

namespace GraphInterpolation.ConcreteHGMembershipV1

open Set UpperHalfPlane MeasureTheory
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalCompactEnergy20261016
open InitialGap.PrincipalInvariantEnergy20261016
open InitialGap.PrincipalGradientOperator20261016
open InitialGap.PrincipalL2GradientDomain20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalLocalHomeomorphism20261016
open InitialGap.PrincipalProperAction20261016
open GraphInterpolation.ConcreteBumpSeedV1
open GraphInterpolation.ConcreteRatioGeometryV1
open GraphInterpolation.ConcreteRatioFDProfileV1
open scoped MatrixGroups Manifold ContDiff ENNReal BigOperators

noncomputable section

private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩

private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩

/-- The candidate is the actual quotient lift with the wider seed and invariant ratio. -/
def actualCandidate (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ) :
    PrincipalSurface (3 ^ (n + 1)) → ℝ :=
  cutoffGraphCandidate n (rhoY (2 * Y)) (ratioY Y) f (ratioY_invariant Y)

@[simp] theorem actualCandidate_projection (n : ℕ) (Y : ℝ)
    (f : OriginalGroup n → ℝ) (z : ℍ) :
    actualCandidate n Y f (principalProjection (3 ^ (n + 1)) z) =
      cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f z := rfl

/-- The actual local inverse coordinate is smooth for the REAL two-dimensional model. -/
theorem ofComplex_real_contMDiffAt (z : ℍ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.ofComplex (z : ℂ) := by
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ UpperHalfPlane.ofComplex (z : ℂ) :=
    UpperHalfPlane.contMDiffAt_ofComplex z.im_pos
  have hh := _root_.contMDiffAt_iff.mp hc
  apply _root_.contMDiffAt_iff.mpr
  exact ⟨hh.1, hh.2.restrict_scalars ℝ⟩

/-- SmoothScalar is derived from the actual lift formula, not quotient smoothness data. -/
theorem actualCandidate_smoothScalar (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) : SmoothScalar (3 ^ (n + 1)) (actualCandidate n Y f) := by
  intro z
  have hl := actual_ratio_cutoffGraphLift_contMDiff n Y hY f
  have hc := (hl (UpperHalfPlane.ofComplex (z : ℂ))).comp (z : ℂ)
    (ofComplex_real_contMDiffAt z)
  change ContDiffAt ℝ ∞ (fun w : ℂ =>
    cutoffGraphLift n (rhoY (2 * Y)) (ratioY Y) f (UpperHalfPlane.ofComplex w)) (z : ℂ)
  exact hc.contDiffAt

/-- Each actual full-coset bundle map is continuous; the inverse action is retained. -/
theorem bundleMap_continuous (N : ℕ) (g : IntegralGroup) : Continuous (bundleMap N g) :=
  (principalProjection_openQuotient N).continuous.comp (smooth_integral_action g⁻¹).continuous

/-- A concrete finite-coset compact cover of the candidate support. -/
def actualSupportCover (n : ℕ) (Y : ℝ) : Set (PrincipalSurface (3 ^ (n + 1))) :=
  ⋃ c : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1)),
    bundleMap (3 ^ (n + 1)) c.out '' (ModularGroup.fd ∩ tsupport (ratioY Y))

theorem actualSupportCover_isCompact (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) :
    IsCompact (actualSupportCover n Y) := by
  apply isCompact_iUnion
  intro c
  exact (ratioY_fd_support_isCompact Y hY).image (bundleMap_continuous _ c.out)

/-- Actual modular reduction and full-integral invariance put every nonzero value in that cover. -/
theorem actualCandidate_support_subset (n : ℕ) (Y : ℝ) (f : OriginalGroup n → ℝ) :
    Function.support (actualCandidate n Y f) ⊆ actualSupportCover n Y := by
  intro q hq
  obtain ⟨c, z, hfd, heq⟩ := principalBundle_covers (3 ^ (n + 1)) q
  have hv : actualCandidate n Y f (bundleMap (3 ^ (n + 1)) c.out z) ≠ 0 :=
    heq.symm ▸ hq
  have hr : ratioY Y (c.out⁻¹ • z) ≠ 0 := by
    apply left_ne_zero_of_mul
    simpa only [actualCandidate, bundleMap, cutoffGraphCandidate_projection,
      cutoffGraphLift] using hv
  have hz : ratioY Y z ≠ 0 := by
    rw [ratioY_invariant Y c.out⁻¹ z] at hr
    exact hr
  exact mem_iUnion.mpr ⟨c, z, ⟨hfd, subset_closure hz⟩, heq⟩

/-- Hausdorffness of the original surface converts the concrete cover into compact support. -/
theorem actualCandidate_hasCompactSupport (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) : HasCompactSupport (actualCandidate n Y f) := by
  letI : T2Space (PrincipalSurface (3 ^ (n + 1))) := principalSurface_t2 _
  exact HasCompactSupport.of_support_subset_isCompact
    (actualSupportCover_isCompact n Y hY) (actualCandidate_support_subset n Y f)

theorem actualCandidate_continuous (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) : Continuous (actualCandidate n Y f) :=
  smoothScalar_continuous _ _ (actualCandidate_smoothScalar n Y hY f)

theorem actualCandidate_measurable (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) : Measurable (actualCandidate n Y f) := by
  letI : BorelSpace (PrincipalSurface (3 ^ (n + 1))) :=
    InitialGap.PrincipalChartMeasure20261016.principalSurface_borelSpace _
  exact (actualCandidate_continuous n Y hY f).measurable

/-- Actual scalar L2 membership for the original canonical bundle measure. -/
theorem actualCandidate_memLp (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    MemLp (actualCandidate n Y f) 2 (principalBundleMeasure (3 ^ (n + 1))) := by
  letI : BorelSpace (PrincipalSurface (3 ^ (n + 1))) :=
    InitialGap.PrincipalChartMeasure20261016.principalSurface_borelSpace _
  exact (actualCandidate_continuous n Y hY f).memLp_of_hasCompactSupport
    (actualCandidate_hasCompactSupport n Y hY f)

/-- A constructed member of the ORIGINAL compact smooth core. -/
def actualCompactSmooth (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) (f : OriginalGroup n → ℝ) :
    compactSmoothSpace (3 ^ (n + 1)) :=
  ⟨actualCandidate n Y f, actualCandidate_smoothScalar n Y hY f,
    actualCandidate_hasCompactSupport n Y hY f⟩

@[simp] theorem actualCompactSmooth_coe (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    (actualCompactSmooth n Y hY f : PrincipalSurface (3 ^ (n + 1)) → ℝ) =
      actualCandidate n Y f := rfl

/-- The canonical core lift into the SAME original Hilbert form domain. -/
def actualHilbert (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) (f : OriginalGroup n → ℝ) :
    HilbertDomain (3 ^ (n + 1)) :=
  coreHilbertLift _ (scalarCoreEquiv _ (actualCompactSmooth n Y hY f))

@[simp] theorem actualHilbert_scalar (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    scalarInclusion _ (actualHilbert n Y hY f) =
      scalarOperator _ (actualCompactSmooth n Y hY f) := rfl

/-- Its scalar representative is the concrete candidate almost everywhere, not an abstract class. -/
theorem actualHilbert_scalar_ae (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    (scalarInclusion _ (actualHilbert n Y hY f) : PrincipalSurface (3 ^ (n + 1)) → ℝ)
      =ᵐ[principalBundleMeasure (3 ^ (n + 1))] actualCandidate n Y f := by
  rw [actualHilbert_scalar]
  exact scalarOperator_ae _ (actualCompactSmooth n Y hY f)

@[simp] theorem actualHilbert_gradient (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    gradientProjection _ (actualHilbert n Y hY f) =
      gradientOperator _ (show 3 ≤ 3 ^ (n + 1) from Fact.out)
        (actualCompactSmooth n Y hY f) := by
  exact l2GradientOperator_scalarCoreEquiv _ (actualCompactSmooth n Y hY f)

/-- Exact original form-energy identification; no quantitative energy bound is supplied. -/
theorem actualHilbert_energy (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y) (f : OriginalGroup n → ℝ) :
    ENNReal.ofReal (energyBilinear _ (actualHilbert n Y hY f) (actualHilbert n Y hY f)) =
      dirichletEnergy (3 ^ (n + 1)) (actualCompactSmooth n Y hY f)
        (actualCompactSmooth n Y hY f).property.1.differentiable :=
  core_energy (3 ^ (n + 1)) (actualCompactSmooth n Y hY f)

/-- The actual geometric energy is finite, without an energy-comparison certificate. -/
theorem actualCandidate_dirichletEnergy_lt_top (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    dirichletEnergy _ (actualCandidate n Y f)
      (actualCandidate_smoothScalar n Y hY f).differentiable < ⊤ :=
  compact_dirichletEnergy_lt_top _ _ (actualCandidate_smoothScalar n Y hY f)
    (actualCandidate_hasCompactSupport n Y hY f)

end
end GraphInterpolation.ConcreteHGMembershipV1
