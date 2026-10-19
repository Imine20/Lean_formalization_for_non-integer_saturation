import InitialGap.PolarChain
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016

/-- Genuine Hessian chain rule along a twice differentiable curve in the
positive-height domain. The velocity and acceleration are actual derivatives. -/
theorem curveHessian_hasDerivAt {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    {p v : ℝ → ℝ × ℝ} {t : ℝ} {a : ℝ × ℝ}
    (hp : p t ∈ upperCoordinateDomain)
    (hp' : HasDerivAt p (v t) t) (hv' : HasDerivAt v a t) :
    HasDerivAt (fun r => fderiv ℝ f (p r) (v r))
      (fderiv ℝ (fderiv ℝ f) (p t) (v t) (v t) + fderiv ℝ f (p t) a) t := by
  have hs := hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds hp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (p t) :=
    (hs.fderiv_right (m := 1) (by
      change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hp').clm_apply hv'

/-- Mixed directional derivatives commute by natural smoothness on the open domain. -/
theorem ambientHessian_symmetric {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    {p : ℝ × ℝ} (hp : p ∈ upperCoordinateDomain) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f) p v w = fderiv ℝ (fderiv ℝ f) p w v := by
  exact (hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds hp)).isSymmSndFDerivAt
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top) v w

end InitialGap.SphericalMultiplier20261016
