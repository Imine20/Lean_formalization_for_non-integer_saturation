import InitialGap.PrincipalScalarLocalControl

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter Metric
open scoped ENNReal ContDiff
namespace InitialGap.PrincipalCutoffGradient20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalGradientOperator20261016 PrincipalLocalWeakTesting20261016

/-- Actual smooth compact cutoff of every original compact smooth core member. -/
theorem cutoffLift_hasCompactSupport (N : ℕ) (f : compactSmoothSpace N)
    (c : ℂ) (χ : ContDiffBump c) :
    HasCompactSupport (fun w => χ w * scalarLift N f w) :=
  χ.hasCompactSupport.mul_right

/-- Cutoff scalar membership is derived on the original core, in actual complex
Euclidean volume. It is not supplied as a domain certificate. -/
theorem cutoffLift_memLp (N : ℕ) (f : compactSmoothSpace N)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im}) :
    MemLp (fun w => χ w * scalarLift N f w) 2 (volume : Measure ℂ) :=
  (cutoffLift_contDiff N f f.property.1 c χ hχ).continuous.memLp_of_hasCompactSupport
    (cutoffLift_hasCompactSupport N f c χ)

/-- The genuine cutoff derivative also belongs to Euclidean L² for each fixed
core member. This proves membership, not convergence of the sequence. -/
theorem cutoffLift_derivative_memLp (N : ℕ) (f : compactSmoothSpace N)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im}) (v : ℂ) :
    MemLp (fun w => fderiv ℝ (fun x => χ x * scalarLift N f x) w v)
      2 (volume : Measure ℂ) := by
  have hu := cutoffLift_contDiff N f f.property.1 c χ hχ
  exact ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((cutoffLift_hasCompactSupport N f c χ).fderiv_apply ℝ v)

/-- Exact product rule for the actual compact cutoff, valid globally including
points where the uncut extension need not be differentiable. -/
theorem cutoffLift_derivative (N : ℕ) (f : compactSmoothSpace N)
    (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im}) (w v : ℂ) :
    fderiv ℝ (fun x => χ x * scalarLift N f x) w v =
      χ w * fderiv ℝ (scalarLift N f) w v +
        scalarLift N f w * fderiv ℝ (χ : ℂ → ℝ) w v := by
  by_cases hw : w ∈ tsupport (χ : ℂ → ℝ)
  · have hpos : 0 < w.im := hχ (by rwa [χ.tsupport_eq] at hw)
    have hf : DifferentiableAt ℝ (scalarLift N f) w :=
      (f.property.1 ⟨w,hpos⟩).differentiableAt (by simp)
    have hχsmooth : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
    rw [fderiv_fun_mul (hχsmooth.differentiable (by simp)).differentiableAt hf]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  · have he : (fun x => χ x * scalarLift N f x) =ᶠ[𝓝 w] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with x hx
      simp [hx]
    rw [he.fderiv_eq, (HasFDerivAt.of_notMem_tsupport ℝ hw).fderiv,
      image_eq_zero_of_notMem_tsupport hw]
    simp

end InitialGap.PrincipalCutoffGradient20261016
