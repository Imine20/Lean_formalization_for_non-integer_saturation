import InitialGap.PrincipalGradientOperator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory Metric
open scoped ContDiff
namespace InitialGap.PrincipalLocalWeakTesting20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016

/-- An ACTUAL compact smooth extension of the scalar pullback near a local test,
constructed by multiplying by an actual Euclidean smooth bump. -/
theorem cutoffLift_contDiff (N : ℕ) (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im}) :
    ContDiff ℝ ∞ (fun w => χ w * scalarLift N f w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ tsupport (χ : ℂ → ℝ)
  · have hpos : 0 < w.im := hχ (by rwa [χ.tsupport_eq] at hw)
    exact χ.contDiff.contDiffAt.mul (hf ⟨w,hpos⟩)
  · have he : (fun v => χ v * scalarLift N f v) =ᶠ[𝓝 w] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with v hv
      simp [hv]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- Genuine local integration by parts for the actual quotient scalar pullback.
Tests are compactly supported inside the inner ball of an actual bump whose
outer ball lies in the upper half-plane. There is no supplied weak derivative. -/
theorem scalarLift_local_integration_by_parts (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im})
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ ball c χ.rIn) (v : ℂ) :
    (∫ w : ℂ, φ w * fderiv ℝ (scalarLift N f) w v) =
      - ∫ w : ℂ, fderiv ℝ φ w v * scalarLift N f w := by
  let u : ℂ → ℝ := fun w => χ w * scalarLift N f w
  have hu : ContDiff ℝ ∞ u := cutoffLift_contDiff N f hf c χ hχ
  have hcu : HasCompactSupport u := χ.hasCompactSupport.mul_right
  have hdu : Continuous (fun w => fderiv ℝ u w v) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun w => fderiv ℝ φ w v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun w => fderiv ℝ φ w v * u w) :=
    (hdφ.mul hu.continuous).integrable_of_hasCompactSupport hcu.mul_left
  have h2 : Integrable (fun w => φ w * fderiv ℝ u w v) :=
    (hφ.continuous.mul hdu).integrable_of_hasCompactSupport hcφ.mul_right
  have h3 : Integrable (fun w => φ w * u w) :=
    (hφ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hcφ.mul_right
  have he1 : (fun w => φ w * fderiv ℝ (scalarLift N f) w v) =
      (fun w => φ w * fderiv ℝ u w v) := by
    funext w
    by_cases hw : w ∈ tsupport φ
    · have he : u =ᶠ[𝓝 w] scalarLift N f := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball (hsφ hw)] with x hx
        simp [u,hx]
      rw [he.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hw]
      simp
  have he2 : (fun w => fderiv ℝ φ w v * scalarLift N f w) =
      (fun w => fderiv ℝ φ w v * u w) := by
    funext w
    by_cases hw : w ∈ tsupport φ
    · simp [u, χ.one_of_mem_closedBall (ball_subset_closedBall (hsφ hw))]
    · rw [(HasFDerivAt.of_notMem_tsupport ℝ hw).fderiv]
      simp
  rw [he1,he2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun w _ => (hφ.differentiable (by simp)) w)
    (fun w _ => (hu.differentiable (by simp)) w)

end InitialGap.PrincipalLocalWeakTesting20261016

namespace InitialGap.PrincipalLocalWeakTesting20261016
open AnalyticDensity20261016 PrincipalComplexAtlas20261016
open PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016

/-- Test bumps are constructed inside EVERY actual quotient chart target. -/
theorem exists_chart_test_bump (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N)
    (z : ℂ) (hz : z ∈ (complexChart N hN q).target) :
    ∃ χ : ContDiffBump z, closedBall z χ.rOut ⊆ (complexChart N hN q).target := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (complexChart N hN q).open_target z hz
  let χ : ContDiffBump z := {
    rIn := ε/4
    rOut := ε/2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  refine ⟨χ,?_⟩
  exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hsub

/-- Genuine local weak-gradient testing in the derived quotient charts.
Both chart and scalar function are the originals. The test domain is derived
inside the actual target, with no extension or integration-by-parts premise. -/
theorem quotient_chart_integration_by_parts (N : ℕ) (hN : 3 ≤ N)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (q : PrincipalSurface N)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ (complexChart N hN q).target)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ ball c χ.rIn) (v : ℂ) :
    (∫ w : ℂ, φ w * fderiv ℝ (f ∘ (complexChart N hN q).symm) w v) =
      - ∫ w : ℂ, fderiv ℝ φ w v * f ((complexChart N hN q).symm w) := by
  have he : f ∘ (complexChart N hN q).symm = scalarLift N f := by
    funext w
    exact congrArg f (complexChart_inverse_projection N hN q w)
  rw [he]
  change (∫ w : ℂ, φ w * fderiv ℝ (scalarLift N f) w v) =
    - ∫ w : ℂ, fderiv ℝ φ w v * (f ∘ (complexChart N hN q).symm) w
  rw [he]
  exact scalarLift_local_integration_by_parts N f hf c χ
    (fun w hw => complexChart_target_im_pos N hN q w (hχ hw)) φ hφ hcφ hsφ v

end InitialGap.PrincipalLocalWeakTesting20261016
