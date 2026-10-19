import InitialGap.ActualMultiplierClosed
import InitialGap.ActualFiniteSmoothPretrace
import InitialGap.ActualL2SubsequenceV2

open MeasureTheory UpperHalfPlane Filter
open scoped ENNReal MatrixGroups BigOperators ContDiff Topology
noncomputable section
namespace InitialGap.FinitePretrace20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016 SphericalMultiplier20261016
open WeakPretraceLimit20261016

/-- The smooth multiplier needs only an original L2 class with an actual smooth
same-parameter representative, not membership of the regularized class in HG. -/
theorem smooth_L2_coefficient {N : ℕ} [NeZero N] [Fact (3 ≤ N)]
    {s R : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R)
    (f : Lp ℝ 2 (principalBundleMeasure N)) (U : SmoothInvariant N)
    (hag : (f : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N] U.descent)
    (hpde : ∀ x : ℍ, hyperbolicLaplacian U.ambient x =
      s*(1-s)*U.ambient (x.re,x.im)) (z : ℍ) :
    (∫ q, f q * realRow N R z q ∂principalBundleMeasure N) =
      cutoffTransform R s * U.ambient (z.re,z.im) := by
  have hi : Integrable (fun q => realRow N R z q * U.descent q)
      (principalBundleMeasure N) := by
    apply (L2_row_integrable N hR z f).congr
    filter_upwards [hag] with q hq
    rw [hq]
  calc
    _ = ∫ q, realRow N R z q * U.descent q ∂principalBundleMeasure N := by
      apply integral_congr_ae
      filter_upwards [hag] with q hq
      rw [hq, mul_comm]
    _ = ∫ x : ℍ, (cutoffSeed R z x).toReal * U.ambient (x.re,x.im)
        ∂halfPlaneArea := cutoff_weighted_signed_unfold N hR z _
      U.measurable_descent hi (cutoff_lift_integrable N hR z _ U.measurable_descent hi)
    _ = _ := actual_eigenfunction_cutoff_multiplier_closed hs0 hs1 hR U.smooth hpde z

/-- Pairing against each actual sharp L2 row converges at every fixed center. -/
theorem sharp_pairing_tendsto {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 ≤ R)
    {f : ℕ → Lp ℝ 2 (principalBundleMeasure N)}
    {g : Lp ℝ 2 (principalBundleMeasure N)} (hf : Tendsto f atTop (𝓝 g)) (z : ℍ) :
    Tendsto (fun n => ∫ q, f n q * realRow N R z q ∂principalBundleMeasure N)
      atTop (𝓝 (∫ q, g q * realRow N R z q ∂principalBundleMeasure N)) := by
  have he (v : Lp ℝ 2 (principalBundleMeasure N)) :
      (∫ q, v q * realRow N R z q ∂principalBundleMeasure N) =
        inner ℝ (rowL2 N hR z) v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rowL2_ae N hR z] with q hq
    simp [RCLike.inner_apply, hq, mul_comm]
  simp_rw [he]
  exact fixed_row_pairing_tendsto hf _

/-- Genuine functional bridge. Its smooth same-lambda premises must be instantiated
by the separately proved regularizer; they are not asserted for weak inputs. -/
theorem sharp_coefficient_limit_ae {N : ℕ} [NeZero N] [Fact (3 ≤ N)]
    {s R : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 ≤ R)
    {f : ℕ → Lp ℝ 2 (principalBundleMeasure N)}
    {g : Lp ℝ 2 (principalBundleMeasure N)} (U : ℕ → SmoothInvariant N)
    (hf : Tendsto f atTop (𝓝 g))
    (hag : ∀ n, (f n : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N] (U n).descent)
    (hpde : ∀ n (x : ℍ), hyperbolicLaplacian (U n).ambient x =
      s*(1-s)*(U n).ambient (x.re,x.im)) :
    ∀ᵐ q ∂principalBundleMeasure N,
      (∫ p, g p * realRow N R (Quotient.out q) p ∂principalBundleMeasure N) =
        cutoffTransform R s * g q := by
  apply coefficient_limit_ae (cutoffTransform R s) hf hag
  · intro q
    exact sharp_pairing_tendsto hR hf (Quotient.out q)
  · intro n q
    have h := smooth_L2_coefficient hs0 hs1 hR (f n) (U n) (hag n) (hpde n)
      (Quotient.out q)
    have hout : principalProjection N (Quotient.out q) = q := Quotient.out_eq q
    simpa only [← SmoothInvariant.descent_projection, hout] using h

end InitialGap.FinitePretrace20261016
