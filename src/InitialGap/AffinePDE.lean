import InitialGap.AmbientHessian
import InitialGap.AffineRadial

open scoped ContDiff Topology
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open UpperHalfPlane

def affineAmbient (z : ℍ) (p : ℝ × ℝ) : ℝ × ℝ := (z.re, 0) + z.im • p

@[simp] theorem affineAmbient_actual (z x : ℍ) :
    affineAmbient z (x.re, x.im) = ((affine z x).re, (affine z x).im) := by
  simp [affineAmbient]

theorem affineAmbient_smooth (z : ℍ) : ContDiff ℝ ∞ (affineAmbient z) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

theorem affineAmbient_mem (z : ℍ) {p : ℝ × ℝ} (hp : p ∈ upperCoordinateDomain) :
    affineAmbient z p ∈ upperCoordinateDomain := by
  simpa [upperCoordinateDomain, affineAmbient] using mul_pos z.im_pos hp

theorem affinePullback_smooth {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (z : ℍ) :
    ContDiffOn ℝ ∞ (f ∘ affineAmbient z) upperCoordinateDomain :=
  hf.comp (affineAmbient_smooth z).contDiffOn (fun _ hp => affineAmbient_mem z hp)

/-- Second derivative along an actual differentiable ambient curve, with
membership near the base point supplied by the open positive-height domain. -/
theorem curve_second_deriv {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    {p v : ℝ → ℝ × ℝ} {t : ℝ} {a : ℝ × ℝ}
    (hp : p t ∈ upperCoordinateDomain)
    (hp' : ∀ r, HasDerivAt p (v r) r) (hv' : HasDerivAt v a t) :
    deriv (deriv (f ∘ p)) t =
      fderiv ℝ (fderiv ℝ f) (p t) (v t) (v t) + fderiv ℝ f (p t) a := by
  have he : deriv (f ∘ p) =ᶠ[nhds t] fun r => fderiv ℝ f (p r) (v r) := by
    filter_upwards [(hp' t).continuousAt.tendsto.eventually
      (upperCoordinateDomain_isOpen.mem_nhds hp)] with r hr
    have hd := (hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds hr)).differentiableAt
      (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt r (hp' r)).deriv
  rw [he.deriv_eq]
  exact (curveHessian_hasDerivAt hf (p := p) (v := v) hp (hp' t) hv').deriv

theorem affinePullback_partialXX {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (z : ℍ) {p : ℝ × ℝ}
    (hp : p ∈ upperCoordinateDomain) :
    partialXX (f ∘ affineAmbient z) p = z.im ^ 2 * partialXX f (affineAmbient z p) := by
  have hd (r : ℝ) : HasDerivAt (fun x => affineAmbient z (x, p.2))
      (z.im • ((1, 0) : ℝ × ℝ)) r := by
    simpa [affineAmbient] using
      (HasDerivAt.const_smul z.im ((hasDerivAt_id r).prodMk (hasDerivAt_const r p.2))).const_add (z.re, 0)
  have h := curve_second_deriv hf (p := fun x => affineAmbient z (x, p.2))
    (v := fun _ => z.im • ((1, 0) : ℝ × ℝ)) (t := p.1) (a := 0)
    (affineAmbient_mem z hp) hd (hasDerivAt_const p.1 _)
  rw [partialXX_eq_hessian hf (affineAmbient_mem z hp)]
  change deriv (deriv (fun x => f (affineAmbient z (x, p.2)))) p.1 = _
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, map_zero, add_zero] at h
  simpa only [Function.comp_def, pow_two, mul_assoc] using h

theorem affinePullback_partialYY {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (z : ℍ) {p : ℝ × ℝ}
    (hp : p ∈ upperCoordinateDomain) :
    partialYY (f ∘ affineAmbient z) p = z.im ^ 2 * partialYY f (affineAmbient z p) := by
  have hd (r : ℝ) : HasDerivAt (fun y => affineAmbient z (p.1, y))
      (z.im • ((0, 1) : ℝ × ℝ)) r := by
    simpa [affineAmbient] using
      (HasDerivAt.const_smul z.im ((hasDerivAt_const r p.1).prodMk (hasDerivAt_id r))).const_add (z.re, 0)
  have h := curve_second_deriv hf (p := fun y => affineAmbient z (p.1, y))
    (v := fun _ => z.im • ((0, 1) : ℝ × ℝ)) (t := p.2) (a := 0)
    (affineAmbient_mem z hp) hd (hasDerivAt_const p.2 _)
  rw [partialYY_eq_hessian hf (affineAmbient_mem z hp)]
  change deriv (deriv (fun y => f (affineAmbient z (p.1, y)))) p.2 = _
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, map_zero, add_zero] at h
  simpa only [Function.comp_def, pow_two, mul_assoc] using h

theorem affinePullback_laplacian {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) (z x : ℍ) :
    hyperbolicLaplacian (f ∘ affineAmbient z) x = hyperbolicLaplacian f (affine z x) := by
  unfold hyperbolicLaplacian
  rw [affinePullback_partialXX hf z x.im_pos, affinePullback_partialYY hf z x.im_pos,
    affineAmbient_actual, affine_im]
  ring

theorem affinePullback_eigenfunction {f : ℝ × ℝ → ℝ} {lam : ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x = lam * f (x.re, x.im)) (z x : ℍ) :
    hyperbolicLaplacian (f ∘ affineAmbient z) x = lam * (f ∘ affineAmbient z) (x.re, x.im) := by
  rw [affinePullback_laplacian hf, hPDE]
  simp

end InitialGap.SphericalMultiplier20261016
