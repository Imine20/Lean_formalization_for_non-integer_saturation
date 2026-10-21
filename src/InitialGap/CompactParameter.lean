import InitialGap.PolarChain
import Mathlib.Analysis.Calculus.ParametricIntegral

open scoped ContDiff Topology
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open MeasureTheory Metric Set

/-- Actual radial derivative of a smooth function of two real parameters. -/
def parameterVelocity (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0)

theorem parameterVelocity_smooth {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (parameterVelocity F) := by
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem parameterVelocity_continuous {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) : Continuous (parameterVelocity F) := by
  exact ((hF.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)

theorem parameter_hasDerivAt {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (t θ : ℝ) :
    HasDerivAt (fun r => F (r, θ)) (parameterVelocity F (t, θ)) t := by
  exact (hF.differentiable (by simp) (t, θ)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))

theorem parameter_second_deriv {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (t θ : ℝ) :
    deriv (fun r => deriv (fun q => F (q, θ)) r) t =
      parameterVelocity (parameterVelocity F) (t, θ) := by
  have he : (fun r => deriv (fun q => F (q, θ)) r) =
      fun r => parameterVelocity F (r, θ) := by
    funext r
    exact (parameter_hasDerivAt hF r θ).deriv
  rw [he]
  exact (parameter_hasDerivAt (parameterVelocity_smooth hF) t θ).deriv

/-- Compact parameter differentiation with bounds proved from smoothness on a
compact rectangle. No mean ODE or derivative-under-integral hypothesis. -/
theorem compactParameter_hasDerivAt {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (t a b : ℝ) :
    HasDerivAt (fun r => ∫ θ in Set.Icc a b, F (r, θ))
      (∫ θ in Set.Icc a b, parameterVelocity F (t, θ)) t := by
  have hv := parameterVelocity_continuous hF
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_Icc : IsCompact (Set.Icc a b))).bddAbove_image
    hv.norm.continuousOn
  have hslice (r : ℝ) : Continuous (fun θ => F (r, θ)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hvslice (r : ℝ) : Continuous (fun θ => parameterVelocity F (r, θ)) :=
    hv.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Icc a b)) (s := ball t 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds t (by norm_num))
    (Filter.Eventually.of_forall (fun r => (hslice r).aestronglyMeasurable))
    ((hslice t).continuousOn.integrableOn_Icc)
    (hvslice t).aestronglyMeasurable ?_
    (integrableOn_const measure_Icc_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    intro r hr
    exact hC (Set.mem_image_of_mem _ ⟨ball_subset_closedBall hr, hθ⟩)
  · exact Filter.Eventually.of_forall (fun θ r _ => parameter_hasDerivAt hF r θ)

end InitialGap.SphericalMultiplier20261016
