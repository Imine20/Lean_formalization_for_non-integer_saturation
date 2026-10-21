import InitialGap.PrincipalCanonicalNonescape
import InitialGap.PrincipalGradientHilbertForm

/-! Continuous extension of the fixed compact-head inequality to the actual
Hilbert form domain, using its genuine dense original smooth core. -/
noncomputable section
open Set MeasureTheory Topology
namespace InitialGap.PrincipalHilbertNonescape20261016
open AnalyticDensity20261016 PrincipalCompactEnergy20261016 PrincipalInvariantEnergy20261016
open PrincipalGradientOperator20261016 PrincipalL2GradientDomain20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalFixedCuspCore20261016 PrincipalCanonicalNonescape20261016

variable (N : ℕ) [NeZero N]

def scalarMask (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) (u : ScalarL2 N) : ScalarL2 N :=
  (MemLp.indicator hK.nullMeasurableSet (Lp.memLp u)).toLp (K.indicator (u : PrincipalSurface N → ℝ))

lemma scalarMask_ae (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) (u : ScalarL2 N) :
    (scalarMask N K hK u : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N]
      K.indicator (u : PrincipalSurface N → ℝ) :=
  (MemLp.indicator hK.nullMeasurableSet (Lp.memLp u)).coeFn_toLp

lemma scalarMask_add (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) (u v : ScalarL2 N) :
    scalarMask N K hK (u+v) = scalarMask N K hK u + scalarMask N K hK v := by
  apply Lp.ext
  filter_upwards [scalarMask_ae N K hK (u+v), scalarMask_ae N K hK u,
    scalarMask_ae N K hK v, Lp.coeFn_add u v,
    Lp.coeFn_add (scalarMask N K hK u) (scalarMask N K hK v)] with q hsum hu hv hadd hr
  rw [hsum,hr]
  simp only [Pi.add_apply]
  rw [hu,hv]
  by_cases hq : q ∈ K
  · simp only [indicator_of_mem hq]
    simpa only [Pi.add_apply] using hadd
  · simp only [indicator_of_notMem hq,add_zero]

lemma scalarMask_smul (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) (c : ℝ) (u : ScalarL2 N) :
    scalarMask N K hK (c • u) = c • scalarMask N K hK u := by
  apply Lp.ext
  filter_upwards [scalarMask_ae N K hK (c • u), scalarMask_ae N K hK u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (scalarMask N K hK u)] with q hcu hu hsmul hr
  rw [hcu,hr]
  simp only [Pi.smul_apply]
  rw [hu]
  by_cases hq : q ∈ K <;> simp [hq,hsmul]

lemma scalarMask_norm_le (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) (u : ScalarL2 N) :
    ‖scalarMask N K hK u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [scalarMask_ae N K hK u] with q he
  rw [he]
  by_cases hq : q ∈ K <;> simp [hq]

def scalarMaskCLM (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) : ScalarL2 N →L[ℝ] ScalarL2 N :=
  ({toFun := scalarMask N K hK, map_add' := scalarMask_add N K hK,
    map_smul' := scalarMask_smul N K hK} : ScalarL2 N →ₗ[ℝ] ScalarL2 N).mkContinuous 1
      (fun u => by
        change ‖scalarMask N K hK u‖ ≤ 1 * ‖u‖
        simpa only [one_mul] using scalarMask_norm_le N K hK u)

lemma scalarMask_norm_sq (K : Set (PrincipalSurface N)) (hK : MeasurableSet K) (u : ScalarL2 N) :
    ‖scalarMask N K hK u‖ ^ 2 = ∫ q in K, u q ^ 2 ∂principalBundleMeasure N := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [scalarMask_ae N K hK u] with q he
  rw [he]
  by_cases hq : q ∈ K <;> simp [hq,pow_two]

def coreRestriction (Y : ℝ) : ScalarL2 N →L[ℝ] ScalarL2 N :=
  scalarMaskCLM N (fixedCuspCore N Y) (fixedCuspCore_measurable N Y)

lemma coreRestriction_norm_sq (Y : ℝ) (u : ScalarL2 N) :
    ‖coreRestriction N Y u‖ ^ 2 =
      ∫ q in fixedCuspCore N Y, u q ^ 2 ∂principalBundleMeasure N :=
  scalarMask_norm_sq N (fixedCuspCore N Y) (fixedCuspCore_measurable N Y) u

lemma scalarOperator_norm_sq (f : compactSmoothSpace N) :
    ‖scalarOperator N f‖ ^ 2 = ∫ q, (f : PrincipalSurface N → ℝ) q ^ 2 ∂principalBundleMeasure N := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarOperator_ae N f] with q he
  rw [he]
  simp [pow_two]

lemma coreRestriction_scalarOperator_norm_sq (Y : ℝ) (f : compactSmoothSpace N) :
    ‖coreRestriction N Y (scalarOperator N f)‖ ^ 2 =
      ∫ q in fixedCuspCore N Y, (f : PrincipalSurface N → ℝ) q ^ 2 ∂principalBundleMeasure N := by
  rw [coreRestriction_norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (scalarOperator_ae N f)] with q he
  rw [he]

variable [Fact (3 ≤ N)]

lemma core_l2_nonescape (Y : ℝ) (hY : 1 ≤ Y) (u : scalarL2Core N) :
    ‖scalarInclusion N (coreHilbertLift N u)‖ ^ 2 ≤
      (1+32*CuspHardy.cutoffC^2) * ‖coreRestriction N Y (scalarInclusion N (coreHilbertLift N u))‖ ^ 2 +
      8 * ‖gradientProjection N (coreHilbertLift N u)‖ ^ 2 := by
  obtain ⟨f,rfl⟩ := (scalarCoreEquiv N).surjective u
  have h := actual_compact_core_nonescape_integral N Y hY f f.property.1 f.property.2
  rw [← scalarOperator_norm_sq N f, ← coreRestriction_scalarOperator_norm_sq N Y f,
    ← gradientOperator_norm_sq N (show 3 ≤ N from Fact.out) f] at h
  simp only [scalar_coreHilbertLift,gradient_coreHilbertLift,l2GradientOperator_scalarCoreEquiv]
  change ‖scalarOperator N f‖ ^ 2 ≤
    (1+32*CuspHardy.cutoffC^2) * ‖coreRestriction N Y (scalarOperator N f)‖ ^ 2 +
      8 * ‖gradientOperator N (show 3 ≤ N from Fact.out) f‖ ^ 2
  exact h

/-- The genuine original fixed compact mass controls every actual closed-gradient
form-domain element. This is a continuous extension from the proved dense core. -/
theorem actual_hilbert_nonescape (Y : ℝ) (hY : 1 ≤ Y) (u : HilbertDomain N) :
    ‖scalarInclusion N u‖ ^ 2 ≤
      (1+32*CuspHardy.cutoffC^2) * ‖coreRestriction N Y (scalarInclusion N u)‖ ^ 2 +
      8 * ‖gradientProjection N u‖ ^ 2 := by
  let S : Set (HilbertDomain N) := {x | ‖scalarInclusion N x‖ ^ 2 ≤
    (1+32*CuspHardy.cutoffC^2) * ‖coreRestriction N Y (scalarInclusion N x)‖ ^ 2 +
    8 * ‖gradientProjection N x‖ ^ 2}
  have hclosed : IsClosed S := isClosed_le ((scalarInclusion N).continuous.norm.pow 2)
    ((continuous_const.mul (((coreRestriction N Y).continuous.comp (scalarInclusion N).continuous).norm.pow 2)).add
      (continuous_const.mul ((gradientProjection N).continuous.norm.pow 2)))
  have hcore : range (coreHilbertLift N) ⊆ S := by
    rintro x ⟨v,rfl⟩
    exact core_l2_nonescape N Y hY v
  exact closure_minimal hcore hclosed ((coreHilbertLift_denseRange N) u)

end InitialGap.PrincipalHilbertNonescape20261016
