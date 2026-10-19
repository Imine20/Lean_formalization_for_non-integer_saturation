import InitialGap.PrincipalLocalSecondGreen

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory Metric
open scoped ContDiff
namespace InitialGap.PrincipalLocalTraceGreen20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalLocalWeakTesting20261016 PrincipalLocalSecondGreen20261016

/-- Integrability is derived from the actual compact test and smooth cutoff lift. -/
lemma test_mul_scalarLift_integrable (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im})
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ ball c χ.rIn) :
    Integrable (fun w => φ w * scalarLift N f w) := by
  have he : (fun w => φ w * scalarLift N f w) =
      (fun w => φ w * (χ w * scalarLift N f w)) := by
    funext w
    by_cases hw : w ∈ tsupport φ
    · rw [χ.one_of_mem_closedBall (ball_subset_closedBall (hsφ hw)), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hw]
      simp
  rw [he]
  exact (hφ.mul (cutoffLift_contDiff N f hf c χ hχ).continuous).integrable_of_hasCompactSupport
    hcφ.mul_right

lemma test_mul_coordinateDeriv_integrable (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im})
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ ball c χ.rIn) (v : ℂ) :
    Integrable (fun w => φ w * coordinateDeriv v (scalarLift N f) w) := by
  let u : ℂ → ℝ := fun w => χ w * scalarLift N f w
  have hu : ContDiff ℝ ∞ u := cutoffLift_contDiff N f hf c χ hχ
  have he : (fun w => φ w * coordinateDeriv v (scalarLift N f) w) =
      (fun w => φ w * coordinateDeriv v u w) := by
    funext w
    by_cases hw : w ∈ tsupport φ
    · have heq : u =ᶠ[𝓝 w] scalarLift N f := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball (hsφ hw)] with x hx
        simp [u,hx]
      unfold coordinateDeriv
      rw [heq.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hw]
      simp
  rw [he]
  exact (hφ.mul (coordinateDeriv_smooth v u hu).continuous).integrable_of_hasCompactSupport
    hcφ.mul_right

/-- Actual local second-order integration by parts in both coordinate directions.
There is no assumed Laplacian or Green statement among its hypotheses. -/
theorem scalarLift_trace_green (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im})
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ ball c χ.rIn) :
    (∫ w : ℂ, coordinateDeriv 1 ψ w * coordinateDeriv 1 (scalarLift N f) w +
      coordinateDeriv Complex.I ψ w * coordinateDeriv Complex.I (scalarLift N f) w) =
    ∫ w : ℂ, positiveCoordinateTrace ψ w * scalarLift N f w := by
  have hi (v : ℂ) := test_mul_coordinateDeriv_integrable N f hf c χ hχ
    (coordinateDeriv v ψ) (coordinateDeriv_smooth v ψ hψ).continuous
    (coordinateDeriv_compact v ψ hcψ) ((coordinateDeriv_tsupport v ψ).trans hsψ) v
  have hj (v : ℂ) := test_mul_scalarLift_integrable N f hf c χ hχ
    (coordinateDeriv v (coordinateDeriv v ψ))
    (coordinateDeriv_smooth v _ (coordinateDeriv_smooth v ψ hψ)).continuous
    (coordinateDeriv_compact v _ (coordinateDeriv_compact v ψ hcψ))
    ((coordinateDeriv_tsupport v _).trans ((coordinateDeriv_tsupport v ψ).trans hsψ))
  rw [integral_add (hi 1) (hi Complex.I),
    scalarLift_directional_green N f hf c χ hχ ψ hψ hcψ hsψ 1,
    scalarLift_directional_green N f hf c χ hχ ψ hψ hcψ hsψ Complex.I]
  symm
  calc
    _ = ∫ w : ℂ, -(coordinateDeriv 1 (coordinateDeriv 1 ψ) w * scalarLift N f w +
        coordinateDeriv Complex.I (coordinateDeriv Complex.I ψ) w * scalarLift N f w) := by
      congr 1
      funext w
      unfold positiveCoordinateTrace
      ring
    _ = _ := by rw [integral_neg, integral_add (hj 1) (hj Complex.I)]; ring

end InitialGap.PrincipalLocalTraceGreen20261016
