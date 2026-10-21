import Auxiliary.WeakSpectralSmoothing20261016.PointwiseRegularizationV3

noncomputable section
open MeasureTheory UpperHalfPlane
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016

/-- The variance identity derives Jensen directly, with no boundedness certificate. -/
lemma weighted_square_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k f : X → ℝ} (hk : ∀ x, 0 ≤ k x) (hkm : Integrable k μ)
    (hmass : ∫ x, k x ∂μ = 1) (hkf : Integrable (fun x => k x * f x) μ)
    (hkff : Integrable (fun x => k x * f x ^ 2) μ) :
    (∫ x, k x * f x ∂μ)^2 ≤ ∫ x, k x * f x ^ 2 ∂μ := by
  let c := ∫ x, k x * f x ∂μ
  have hn : 0 ≤ ∫ x, k x * (f x - c)^2 ∂μ :=
    integral_nonneg (fun x => mul_nonneg (hk x) (sq_nonneg _))
  have he : (fun x => k x * (f x - c)^2) =
      fun x => k x * f x ^ 2 - (2*c) * (k x * f x) + c^2 * k x := by
    funext x; ring
  rw [he] at hn
  have hi := integral_add (hkff.sub (hkf.const_mul (2*c))) (hkm.const_mul (c^2))
  change (∫ x, k x * f x ^ 2 - (2*c)*(k x*f x) + c^2*k x ∂μ) = _ at hi
  rw [hi] at hn
  have hj := integral_sub hkff (hkf.const_mul (2*c))
  change (∫ x, k x*f x^2 - (2*c)*(k x*f x) ∂μ) = _ at hj
  simp only [Pi.sub_apply] at hn
  rw [hj, integral_const_mul, integral_const_mul, hmass] at hn
  change c^2 ≤ _
  change 0 ≤ (∫ x, k x * f x ^ 2 ∂μ) - 2*c*c + c^2*1 at hn
  nlinarith

lemma kernelRow_mul_integrable (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) {g : PrincipalSurface N → ℝ}
    (hg : Integrable g (principalBundleMeasure N)) :
    Integrable (fun r => kernelRow N R q r * g r) (principalBundleMeasure N) := by
  induction q using Quotient.inductionOn with | h z =>
    apply hg.bdd_mul
      (c := (InitialGap.RadialRows20261016.rowBound N R z : ℝ) *
        (∫ w, smoothSeed R z w ∂halfPlaneArea)⁻¹)
      (kernelRow_measurable N R _).aestronglyMeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    change ‖kernelRow N R (principalProjection N z) r‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (kernelRow_bounds N hR z r).1]
    exact (kernelRow_bounds N hR z r).2

lemma pointwiseRegularizer_square_le (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R)
    (f : ScalarL2 N) (q : PrincipalSurface N) :
    (pointwiseRegularizer N hR f q)^2 ≤
      ∫ r, kernelRow N R q r * (f r)^2 ∂principalBundleMeasure N := by
  rw [pointwiseRegularizer_integral]
  apply weighted_square_integral_le (fun _ => ENNReal.toReal_nonneg)
    ((kernelRow_memLp N hR q 1).integrable (by simp)) (kernelRow_mass N hR q)
  · exact (kernelRow_memLp N hR q 2).integrable_mul (Lp.memLp f)
  · exact kernelRow_mul_integrable N hR q (Lp.memLp f).integrable_sq

#print axioms pointwiseRegularizer_square_le
end Auxiliary.WeakSpectralSmoothing20261016
