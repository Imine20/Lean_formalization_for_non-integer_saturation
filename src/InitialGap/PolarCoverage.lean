import InitialGap.PolarRadial
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane

def polarInverseVector (x : ℍ) : ℂ :=
  ⟨cosh (dist I x) - 1 / x.im, x.re / x.im⟩

theorem polarInverseVector_norm (x : ℍ) :
    ‖polarInverseVector x‖ = sinh (dist I x) := by
  have hy := x.im_pos.ne'
  have hc := UpperHalfPlane.cosh_dist' I x
  simp only [I_re, I_im, zero_sub, neg_sq, one_pow] at hc
  have hce : 2 * x.im * cosh (dist I x) = x.re ^ 2 + 1 + x.im ^ 2 := by
    rw [hc]
    field_simp
  have hh := cosh_sq_sub_sinh_sq (dist I x)
  have hn : ‖polarInverseVector x‖ ^ 2 = sinh (dist I x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [polarInverseVector]
    field_simp [hy]
    nlinarith [congrArg (fun a : ℝ => x.im ^ 2 * a) hh]
  have hs := sinh_nonneg_iff.mpr (dist_nonneg : 0 ≤ dist I x)
  nlinarith [norm_nonneg (polarInverseVector x)]

/-- Exact coverage off the center. The half-open angle interval includes the
seam once; no unproved polar integration formula is used. -/
theorem polarPoint_coverage {x : ℍ} (hx : x ≠ I) :
    ∃ t θ : ℝ, 0 < t ∧ θ ∈ Set.Ioc (-π) π ∧ polarPoint t θ = x := by
  let t := dist I x
  let θ := Complex.arg (polarInverseVector x)
  have ht : 0 < t := dist_pos.mpr hx.symm
  have hs : sinh t ≠ 0 := (sinh_pos_iff.mpr ht).ne'
  have hy := x.im_pos.ne'
  have hn : ‖polarInverseVector x‖ = sinh t := polarInverseVector_norm x
  have hw : polarInverseVector x ≠ 0 := by
    intro h
    exact hs (hn.symm.trans (by simp [h]))
  have hsin : sin θ = (x.re / x.im) / sinh t := by
    change sin (Complex.arg (polarInverseVector x)) = _
    rw [Complex.sin_arg, hn]
    rfl
  have hcos : cos θ = (cosh t - 1 / x.im) / sinh t := by
    change cos (Complex.arg (polarInverseVector x)) = _
    rw [Complex.cos_arg hw, hn]
    rfl
  have hD : polarDenom t θ = 1 / x.im := by
    unfold polarDenom
    rw [hcos]
    field_simp [hs]
    <;> ring
  refine ⟨t, θ, ht, Complex.arg_mem_Ioc _, ?_⟩
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change polarX t θ = x.re
    unfold polarX
    rw [hD, hsin]
    field_simp [hs, hy]
  · change polarY t θ = x.im
    rw [polarY, hD]
    field_simp

end InitialGap.SphericalMultiplier20261016
