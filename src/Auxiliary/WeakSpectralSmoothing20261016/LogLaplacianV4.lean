import InitialGap.AffinePDE

set_option maxHeartbeats 1000000
noncomputable section
open UpperHalfPlane Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.SphericalMultiplier20261016

def logPullback (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (p.1,Real.exp p.2)

lemma logPullback_partialXX {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (p : ℝ × ℝ) :
    partialXX (logPullback f) p =
      fderiv ℝ (fderiv ℝ f) (p.1,Real.exp p.2) (1,0) (1,0) := by
  have h := curve_second_deriv hf (p := fun x => (x,Real.exp p.2))
    (v := fun _ => ((1,0) : ℝ × ℝ)) (t := p.1) (a := 0)
    (Real.exp_pos p.2)
    (fun x => (hasDerivAt_id x).prodMk (hasDerivAt_const x _))
    (hasDerivAt_const p.1 _)
  simpa only [logPullback,partialXX,Function.comp_def,map_zero,add_zero] using h

lemma logPullback_vertical_deriv {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (p : ℝ × ℝ) :
    deriv (fun t => logPullback f (p.1,t)) p.2 =
      Real.exp p.2 * fderiv ℝ f (p.1,Real.exp p.2) (0,1) := by
  have hp : (p.1,Real.exp p.2) ∈ upperCoordinateDomain := Real.exp_pos p.2
  have hd := ((hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => (p.1,Real.exp t))
      ((0,Real.exp p.2) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (Real.hasDerivAt_exp p.2)
  have hh := (hd.comp_hasDerivAt p.2 ht).deriv
  have hv : ((0,Real.exp p.2) : ℝ × ℝ) = Real.exp p.2 • (0,1) := by ext <;> simp
  simpa only [logPullback,Function.comp_def,hv,map_smul,smul_eq_mul] using hh

lemma logPullback_partialYY {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (p : ℝ × ℝ) :
    partialYY (logPullback f) p =
      Real.exp p.2 ^ 2 * fderiv ℝ (fderiv ℝ f) (p.1,Real.exp p.2) (0,1) (0,1) +
      Real.exp p.2 * fderiv ℝ f (p.1,Real.exp p.2) (0,1) := by
  have h := curve_second_deriv hf (p := fun t => (p.1,Real.exp t))
    (v := fun t => ((0,Real.exp t) : ℝ × ℝ)) (t := p.2)
    (a := (0,Real.exp p.2)) (Real.exp_pos p.2)
    (fun t => (hasDerivAt_const t p.1).prodMk (Real.hasDerivAt_exp t))
    ((hasDerivAt_const p.2 0).prodMk (Real.hasDerivAt_exp p.2))
  have hv : ((0,Real.exp p.2) : ℝ × ℝ) = Real.exp p.2 • (0,1) := by ext <;> simp
  simp only [hv,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at h
  simpa only [logPullback,partialYY,Function.comp_def,pow_two,mul_assoc] using h

/-- Exact primary-sign hyperbolic Laplacian in global logarithmic coordinates. -/
lemma logPullback_laplacian {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (z : ℍ) :
    hyperbolicLaplacian f z =
      -(z.im^2 * partialXX (logPullback f) (z.re,Real.log z.im) +
        partialYY (logPullback f) (z.re,Real.log z.im) -
        deriv (fun t => logPullback f (z.re,t)) (Real.log z.im)) := by
  rw [logPullback_partialXX hf,logPullback_partialYY hf,logPullback_vertical_deriv hf (z.re,Real.log z.im),
    Real.exp_log z.im_pos]
  unfold hyperbolicLaplacian
  rw [partialXX_eq_hessian (p := (z.re,z.im)) hf z.im_pos,partialYY_eq_hessian (p := (z.re,z.im)) hf z.im_pos]
  ring

#print axioms logPullback_laplacian
end Auxiliary.WeakSpectralSmoothing20261016
