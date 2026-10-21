import Auxiliary.WeakSpectralSmoothing20261016.JointKernelV5
import Auxiliary.WeakSpectralSmoothing20261016.RowJensenV4
import Mathlib.MeasureTheory.Integral.Prod

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016
open InitialGap.CanonicalUnfolding20261016

lemma kernelRow_symm (N : ℕ) (R : ℝ) (q r : PrincipalSurface N) :
    kernelRow N R q r = kernelRow N R r q :=
  congrArg ENNReal.toReal (normalizedQuotientKernel_symm N R q r)

lemma weightedSquare_integrable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) :
    Integrable (fun p : PrincipalSurface N × PrincipalSurface N =>
      kernelRow N R p.1 p.2 * (f p.2)^2)
      ((principalBundleMeasure N).prod (principalBundleMeasure N)) := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  have hm : AEStronglyMeasurable (fun p : PrincipalSurface N × PrincipalSurface N =>
      kernelRow N R p.1 p.2 * (f p.2)^2)
      ((principalBundleMeasure N).prod (principalBundleMeasure N)) :=
    ((kernelRow_joint_measurable N hR).mul
    (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).pow_const 2)).aestronglyMeasurable
  apply (integrable_prod_iff' hm).2
  constructor
  · exact Filter.Eventually.of_forall (fun r => by
      simp_rw [kernelRow_symm N R _ r]
      exact ((kernelRow_memLp N hR r 1).integrable (by simp)).mul_const _)
  · have he : (fun r => ∫ q, ‖kernelRow N R q r * (f r)^2‖ ∂principalBundleMeasure N) =
        fun r => (f r)^2 := by
      funext r
      have hn (q : PrincipalSurface N) : ‖kernelRow N R q r * (f r)^2‖ =
          kernelRow N R q r * (f r)^2 :=
        Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      simp_rw [hn, kernelRow_symm N R _ r]
      rw [integral_mul_const, kernelRow_mass N hR r, one_mul]
    rw [he]
    exact (Lp.memLp f).integrable_sq

lemma weightedSquare_total (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) :
    (∫ q, ∫ r, kernelRow N R q r * (f r)^2 ∂principalBundleMeasure N
      ∂principalBundleMeasure N) = ∫ r, (f r)^2 ∂principalBundleMeasure N := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  rw [integral_integral_swap (weightedSquare_integrable N hR f)]
  congr 1
  funext r
  simp_rw [kernelRow_symm N R _ r]
  rw [integral_mul_const, kernelRow_mass N hR r, one_mul]

lemma pointwiseRegularizer_measurable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) : StronglyMeasurable (pointwiseRegularizer N hR f) := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  simp_rw [show pointwiseRegularizer N hR f = fun q =>
    ∫ r, kernelRow N R q r * f r ∂principalBundleMeasure N from
      funext (fun q => pointwiseRegularizer_integral N hR q f)]
  exact (((kernelRow_joint_measurable N hR).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable).integral_prod_right'

lemma pointwiseRegularizer_memLp (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) : MemLp (pointwiseRegularizer N hR f) 2 (principalBundleMeasure N) := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  apply (memLp_two_iff_integrable_sq (pointwiseRegularizer_measurable N hR f).aestronglyMeasurable).2
  apply (weightedSquare_integrable N hR f).integral_prod_left.mono'
    ((pointwiseRegularizer_measurable N hR f).pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pointwiseRegularizer_square_le N hR f q)

lemma scalarL2_norm_sq (N : ℕ) [NeZero N] (f : ScalarL2 N) :
    ‖f‖^2 = ∫ q, (f q)^2 ∂principalBundleMeasure N := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext q
  simp [RCLike.inner_apply, pow_two]

lemma regularizer_toLp_bound (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) :
    ‖(pointwiseRegularizer_memLp N hR f).toLp (pointwiseRegularizer N hR f)‖ ≤ ‖f‖ := by
  letI : IsFiniteMeasure (principalBundleMeasure N) := ⟨principal_mass_finite N⟩
  have he := (pointwiseRegularizer_memLp N hR f).coeFn_toLp
  have hs : ‖(pointwiseRegularizer_memLp N hR f).toLp (pointwiseRegularizer N hR f)‖^2 ≤ ‖f‖^2 := by
    rw [scalarL2_norm_sq, scalarL2_norm_sq]
    calc
      _ = ∫ q, (pointwiseRegularizer N hR f q)^2 ∂principalBundleMeasure N :=
        integral_congr_ae (he.mono (fun _ h => congrArg (fun t : ℝ => t^2) h))
      _ ≤ ∫ q, ∫ r, kernelRow N R q r * (f r)^2 ∂principalBundleMeasure N
          ∂principalBundleMeasure N :=
        integral_mono (pointwiseRegularizer_memLp N hR f).integrable_sq
          (weightedSquare_integrable N hR f).integral_prod_left
          (pointwiseRegularizer_square_le N hR f)
      _ = _ := weightedSquare_total N hR f
  nlinarith [norm_nonneg f,
    norm_nonneg ((pointwiseRegularizer_memLp N hR f).toLp (pointwiseRegularizer N hR f))]

/-- Genuine contraction on the unchanged original canonical quotient L2. -/
def regularizerLinear (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) : ScalarL2 N →ₗ[ℝ] ScalarL2 N where
  toFun f := (pointwiseRegularizer_memLp N hR f).toLp (pointwiseRegularizer N hR f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(pointwiseRegularizer_memLp N hR (f+g)).coeFn_toLp,
      (pointwiseRegularizer_memLp N hR f).coeFn_toLp,
      (pointwiseRegularizer_memLp N hR g).coeFn_toLp,
      Lp.coeFn_add ((pointwiseRegularizer_memLp N hR f).toLp _) ((pointwiseRegularizer_memLp N hR g).toLp _)] with q hfg hf hg hadd
    rw [hadd, hfg]
    simp only [Pi.add_apply]
    rw [hf, hg]
    exact congrFun (map_add (pointwiseRegularizer N hR) f g) q
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(pointwiseRegularizer_memLp N hR (c • f)).coeFn_toLp,
      (pointwiseRegularizer_memLp N hR f).coeFn_toLp,
      Lp.coeFn_smul c ((pointwiseRegularizer_memLp N hR f).toLp _)] with q hcf hf hc
    change ((pointwiseRegularizer_memLp N hR (c • f)).toLp _) q =
      (c • ((pointwiseRegularizer_memLp N hR f).toLp _)) q
    rw [hc, hcf]
    simp only [Pi.smul_apply]
    rw [hf]
    exact congrFun (map_smul (pointwiseRegularizer N hR) c f) q

def regularizer (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) : ScalarL2 N →L[ℝ] ScalarL2 N :=
  (regularizerLinear N hR).mkContinuous 1 (fun f => by
    simpa only [regularizerLinear, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      regularizer_toLp_bound N hR f)

lemma regularizer_norm_le_one (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) :
    ‖regularizer N hR‖ ≤ 1 := by
  apply (regularizer N hR).opNorm_le_bound (by norm_num)
  intro f
  simpa only [regularizer, LinearMap.mkContinuous_apply, regularizerLinear,
    LinearMap.coe_mk, AddHom.coe_mk, one_mul] using regularizer_toLp_bound N hR f

lemma regularizer_ae_integral (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (f : ScalarL2 N) :
    ∀ᵐ q ∂principalBundleMeasure N, regularizer N hR f q =
      ∫ r, kernelRow N R q r * f r ∂principalBundleMeasure N := by
  filter_upwards [(pointwiseRegularizer_memLp N hR f).coeFn_toLp] with q hq
  exact hq.trans (pointwiseRegularizer_integral N hR q f)

#print axioms regularizer_norm_le_one
#print axioms regularizer_ae_integral
end Auxiliary.WeakSpectralSmoothing20261016
