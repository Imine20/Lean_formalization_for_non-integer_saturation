import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual geodesic polar coordinates in the ambient upper half-plane.
No measure transformation or transformed PDE is assumed here. -/
open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane

def polarDenom (t θ : ℝ) : ℝ := cosh t - sinh t * cos θ

theorem polarDenom_pos (t θ : ℝ) : 0 < polarDenom t θ := by
  unfold polarDenom
  by_cases h : 0 ≤ sinh t
  · have hmul := mul_le_mul_of_nonneg_left (cos_le_one θ) h
    have hlt := sinh_lt_cosh (x := t)
    nlinarith
  · have hmul := mul_le_mul_of_nonpos_left (neg_one_le_cos θ) (le_of_not_ge h)
    have hlt := sinh_lt_cosh (x := -t)
    simp only [sinh_neg, cosh_neg] at hlt
    nlinarith

def polarX (t θ : ℝ) : ℝ := sinh t * sin θ / polarDenom t θ
def polarY (t θ : ℝ) : ℝ := 1 / polarDenom t θ

def polarPoint (t θ : ℝ) : ℍ :=
  ⟨⟨polarX t θ, polarY t θ⟩, one_div_pos.mpr (polarDenom_pos t θ)⟩

@[simp] theorem polarPoint_re (t θ : ℝ) : (polarPoint t θ).re = polarX t θ := rfl
@[simp] theorem polarPoint_im (t θ : ℝ) : (polarPoint t θ).im = polarY t θ := rfl

@[simp] theorem polarPoint_zero (θ : ℝ) : polarPoint 0 θ = I := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [polarX, polarY, polarDenom]

theorem polarPoint_periodic (t : ℝ) : Function.Periodic (polarPoint t) (2 * π) := by
  intro θ
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [polarX, polarY, polarDenom, sin_add_two_pi, cos_add_two_pi]

theorem polarX_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => polarX p.1 p.2) := by
  unfold polarX polarDenom
  exact (contDiff_fst.sinh.mul contDiff_snd.sin).div
    (contDiff_fst.cosh.sub (contDiff_fst.sinh.mul contDiff_snd.cos))
    (fun p => (polarDenom_pos p.1 p.2).ne')

theorem polarY_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => polarY p.1 p.2) := by
  unfold polarY polarDenom
  exact contDiff_const.div
    (contDiff_fst.cosh.sub (contDiff_fst.sinh.mul contDiff_snd.cos))
    (fun p => (polarDenom_pos p.1 p.2).ne')

/-- Algebraic metric identity used for both radial distance and Jacobian. -/
theorem polar_metric_identity (t θ : ℝ) :
    (cosh t * cos θ - sinh t)^2 + sin θ ^ 2 = polarDenom t θ ^ 2 := by
  have h := cosh_sq_sub_sinh_sq t
  have htrig := sin_sq_add_cos_sq θ
  have hmul : (cosh t ^ 2 - sinh t ^ 2 - 1) * (cos θ ^ 2 - 1) = 0 := by
    rw [h]; ring
  dsimp [polarDenom]
  nlinarith

theorem polarX_hasDerivAt_radius (t θ : ℝ) :
    HasDerivAt (fun r => polarX r θ) (sin θ / polarDenom t θ ^ 2) t := by
  have hd := (polarDenom_pos t θ).ne'
  have h := ((hasDerivAt_sinh t).mul_const (sin θ)).div
    ((hasDerivAt_cosh t).sub ((hasDerivAt_sinh t).mul_const (cos θ))) hd
  convert h using 1 <;>
    first
    | rfl
    | (simp only [polarDenom, Pi.sub_apply, Pi.mul_apply]
       congr 1
       nlinarith [congrArg (fun a : ℝ => sin θ * a) (cosh_sq_sub_sinh_sq t)])

theorem polarY_hasDerivAt_radius (t θ : ℝ) :
    HasDerivAt (fun r => polarY r θ)
      ((cosh t * cos θ - sinh t) / polarDenom t θ ^ 2) t := by
  have hd := (polarDenom_pos t θ).ne'
  have h := (hasDerivAt_const t (1 : ℝ)).div
    ((hasDerivAt_cosh t).sub ((hasDerivAt_sinh t).mul_const (cos θ))) hd
  convert h using 1 <;>
    first
    | rfl
    | (simp only [polarDenom, Pi.sub_apply, Pi.mul_apply]
       ring)

theorem polarX_hasDerivAt_angle (t θ : ℝ) :
    HasDerivAt (polarX t)
      (sinh t * (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2) θ := by
  have hd := (polarDenom_pos t θ).ne'
  have h := ((hasDerivAt_sin θ).const_mul (sinh t)).div
    ((hasDerivAt_const θ (cosh t)).sub ((hasDerivAt_cos θ).const_mul (sinh t))) hd
  convert h using 1 <;>
    first
    | rfl
    | (simp only [polarDenom, Pi.sub_apply, Pi.mul_apply]
       congr 1
       nlinarith [congrArg (fun a : ℝ => sinh t ^ 2 * a) (sin_sq_add_cos_sq θ)])

theorem polarY_hasDerivAt_angle (t θ : ℝ) :
    HasDerivAt (polarY t) (-sinh t * sin θ / polarDenom t θ ^ 2) θ := by
  have hd := (polarDenom_pos t θ).ne'
  have h := (hasDerivAt_const θ (1 : ℝ)).div
    ((hasDerivAt_const θ (cosh t)).sub ((hasDerivAt_cos θ).const_mul (sinh t))) hd
  convert h using 1 <;>
    first
    | rfl
    | (simp only [polarDenom, Pi.sub_apply, Pi.mul_apply]
       ring)

/-- Signed determinant in the order (radius, angle); orientation is negative. -/
def polarJacobian (t θ : ℝ) : ℝ :=
  (sin θ / polarDenom t θ ^ 2) * (-sinh t * sin θ / polarDenom t θ ^ 2) -
  (sinh t * (cosh t * cos θ - sinh t) / polarDenom t θ ^ 2) *
    ((cosh t * cos θ - sinh t) / polarDenom t θ ^ 2)

theorem polarJacobian_eq (t θ : ℝ) :
    polarJacobian t θ = -sinh t / polarDenom t θ ^ 2 := by
  have hd := (polarDenom_pos t θ).ne'
  have hm := polar_metric_identity t θ
  unfold polarJacobian
  field_simp [show cosh t - sinh t * cos θ ≠ 0 from hd]
  nlinarith [congrArg (fun a : ℝ => sinh t * a) hm]

/-- Cancellation of the ambient determinant with the actual area density.
Identification of this determinant with the derivative is a separate lemma. -/
theorem polar_density_cancel {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    |polarJacobian t θ| / polarY t θ ^ 2 = sinh t := by
  rw [polarJacobian_eq]
  have hs : 0 ≤ sinh t := sinh_nonneg_iff.mpr ht
  have hd := (polarDenom_pos t θ).ne'
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))]
  dsimp [polarY]
  field_simp [hd]
  <;> ring

end InitialGap.SphericalMultiplier20261016
