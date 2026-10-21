import InitialGap.CurveHessian
import InitialGap.HeightLaplacian

open scoped ContDiff Topology
noncomputable section
namespace InitialGap.SphericalMultiplier20261016

theorem ambient_hasDerivAt_x {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {p : ℝ × ℝ}
    (hp : p ∈ upperCoordinateDomain) :
    HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  have hd := (hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds hp)).differentiableAt
    (by simp)
  convert hd.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) using 1 <;>
    first
    | rfl
    | simp [Function.comp_def]

theorem ambient_hasDerivAt_y {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {p : ℝ × ℝ}
    (hp : p ∈ upperCoordinateDomain) :
    HasDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 := by
  have hd := (hf.contDiffAt (upperCoordinateDomain_isOpen.mem_nhds hp)).differentiableAt
    (by simp)
  convert hd.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) using 1 <;>
    first
    | rfl
    | simp [Function.comp_def]

theorem partialXX_eq_hessian {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {p : ℝ × ℝ}
    (hp : p ∈ upperCoordinateDomain) :
    partialXX f p = fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) := by
  have he : (fun x => deriv (fun u => f (u, p.2)) x) =
      fun x => fderiv ℝ f (x, p.2) (1, 0) := by
    funext x
    exact (ambient_hasDerivAt_x hf (p := (x, p.2)) hp).deriv
  unfold partialXX
  rw [he]
  have h := curveHessian_hasDerivAt hf
    (p := fun x => (x, p.2)) (v := fun _ => (1, 0)) (t := p.1) (a := 0) hp
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    (hasDerivAt_const p.1 ((1, 0) : ℝ × ℝ))
  simpa using h.deriv

theorem partialYY_eq_hessian {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain) {p : ℝ × ℝ}
    (hp : p ∈ upperCoordinateDomain) :
    partialYY f p = fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1) := by
  have he : (fun y => deriv (fun v => f (p.1, v)) y) =ᶠ[nhds p.2]
      fun y => fderiv ℝ f (p.1, y) (0, 1) := by
    filter_upwards [eventually_gt_nhds hp] with y hy
    exact (ambient_hasDerivAt_y hf (p := (p.1, y)) hy).deriv
  unfold partialYY
  rw [he.deriv_eq]
  have h := curveHessian_hasDerivAt hf
    (p := fun y => (p.1, y)) (v := fun _ => (0, 1)) (t := p.2) (a := 0) hp
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    (hasDerivAt_const p.2 ((0, 1) : ℝ × ℝ))
  simpa using h.deriv

end InitialGap.SphericalMultiplier20261016
