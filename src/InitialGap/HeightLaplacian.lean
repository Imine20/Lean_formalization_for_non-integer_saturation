import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! Coordinate Laplacian on the actual upper half-plane. All derivatives below
are genuine real derivatives (and thus one-dimensional Frechet derivatives).
No quotient operator identification is asserted. -/
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open UpperHalfPlane

/-- Coordinates extend the height model to the ambient real plane. -/
def heightModel (s : ℝ) (p : ℝ × ℝ) : ℝ := p.2 ^ s

def partialXX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => deriv (fun u => f (u, p.2)) x) p.1

def partialYY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => deriv (fun v => f (p.1, v)) y) p.2

/-- Nonnegative-sign hyperbolic Laplacian in the actual (re,im) coordinates. -/
def hyperbolicLaplacian (f : ℝ × ℝ → ℝ) (z : ℍ) : ℝ :=
  -(z.im ^ 2) * (partialXX f (z.re,z.im) + partialYY f (z.re,z.im))

theorem heightModel_actual (s : ℝ) (z : ℍ) :
    heightModel s (z.re,z.im) = z.im ^ s := rfl

theorem heightModel_smooth (s : ℝ) (z : ℍ) :
    ContDiffAt ℝ ⊤ (heightModel s) (z.re,z.im) := by
  exact contDiffAt_snd.rpow_const_of_ne z.im_pos.ne'

theorem heightModel_partialXX (s : ℝ) (p : ℝ × ℝ) :
    partialXX (heightModel s) p = 0 := by
  simp [partialXX, heightModel]

theorem heightModel_partialYY (s : ℝ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    partialYY (heightModel s) p = s * (s-1) * p.2 ^ (s-2) := by
  have he : (fun y : ℝ => deriv (fun v : ℝ => v ^ s) y) =ᶠ[nhds p.2]
      (fun y => s * y ^ (s-1)) := by
    filter_upwards [eventually_gt_nhds hp] with y hy
    exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
  change deriv (fun y : ℝ => deriv (fun v : ℝ => v ^ s) y) p.2 = _
  rw [he.deriv_eq]
  convert ((Real.hasDerivAt_rpow_const (p := s-1) (Or.inl hp.ne')).const_mul s).deriv using 1 <;> ring

theorem heightModel_eigenfunction (s : ℝ) (z : ℍ) :
    hyperbolicLaplacian (heightModel s) z = s * (1-s) * z.im ^ s := by
  rw [hyperbolicLaplacian, heightModel_partialXX,
    heightModel_partialYY s (z.re,z.im) z.im_pos, zero_add]
  have hr : z.im ^ 2 * z.im ^ (s-2) = z.im ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add z.im_pos]
    congr 1
    ring
  calc
    _ = s * (1-s) * (z.im ^ 2 * z.im ^ (s-2)) := by ring
    _ = _ := by rw [hr]
end InitialGap.SphericalMultiplier20261016
