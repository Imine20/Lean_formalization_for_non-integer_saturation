import InitialGap.GlobalMeasure
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.Compact

open UpperHalfPlane
namespace InitialGap.PrincipalProperAction20261016
open AnalyticDensity20261016
noncomputable section
set_option maxHeartbeats 1600000

/-- An actual fractional-linear map satisfies the undivided complex identity. -/
theorem numerator_identity (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (g 0 0 : ℂ)*(z : ℂ)+(g 0 1 : ℂ) =
      ((g • z : ℍ) : ℂ)*((g 1 0 : ℂ)*(z : ℂ)+(g 1 1 : ℂ)) := by
  have hden : (g 1 0 : ℂ)*(z : ℂ)+(g 1 1 : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp at hi hr
    have hc : (g 1 0 : ℝ) = 0 := by exact_mod_cast hi.resolve_right z.im_pos.ne'
    have hd : (g 1 1 : ℝ) = 0 := by simpa [hc] using hr
    have hdet := InitialGap.integral_det g
    rw [hc,hd] at hdet
    norm_num at hdet
  exact (div_eq_iff hden).mp (mobius_actual g z)

/-- Both coordinate identities of the same actual determinant-one action. -/
theorem coordinate_identities (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (g 0 0 : ℝ)*z.re+(g 0 1 : ℝ) =
      (g • z).re*((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))-
        (g • z).im*((g 1 0 : ℝ)*z.im) ∧
    (g 0 0 : ℝ)*z.im =
      (g • z).re*((g 1 0 : ℝ)*z.im)+
        (g • z).im*((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ)) := by
  constructor
  · simpa using congrArg Complex.re (numerator_identity g z)
  · simpa using congrArg Complex.im (numerator_identity g z)

/-- A common coordinate and inverse-height bound. It will be derived from
compactness, rather than assumed in the final proper-action theorem. -/
def InBox (M : ℝ) (z : ℍ) : Prop := |z.re| ≤ M ∧ z.im ≤ M ∧ 1/z.im ≤ M

theorem coefficients_bound (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ)
    (M : ℝ) (hM : 1 ≤ M) (hz : InBox M z) (hw : InBox M (g • z)) :
    |(g 0 0 : ℝ)| ≤ 2*M^3 ∧
    |(g 0 1 : ℝ)| ≤ M^2+3*M^4 ∧
    |(g 1 0 : ℝ)| ≤ M^2 ∧
    |(g 1 1 : ℝ)| ≤ M+M^3 := by
  let w : ℍ := g • z
  let c : ℝ := g 1 0
  let d : ℝ := g 1 1
  let q : ℝ := c*z.re+d
  let t : ℝ := c*z.im
  let D : ℝ := q^2+t^2
  have hMp : 0 < M := by linarith
  have hD : 0 < D := InitialGap.actual_denominator_pos g z
  have him : w.im = z.im/D := InitialGap.actual_im g z
  have hprod : w.im*D = z.im := (eq_div_iff hD.ne').mp him
  have hDeq : D = z.im*(1/w.im) := by
    rw [mul_one_div]
    apply (eq_div_iff w.im_pos.ne').mpr
    simpa only [mul_comm] using hprod
  have hDup : D ≤ M*M := by
    rw [hDeq]
    exact mul_le_mul hz.2.1 hw.2.2 (by positivity) hMp.le
  have hq : |q| ≤ M := by
    have hs := sq_abs q
    have ht := sq_nonneg t
    dsimp only [D] at hDup
    nlinarith only [hDup, hs, ht, abs_nonneg q, hMp]
  have ht : |t| ≤ M := by
    have hs := sq_abs t
    have hq := sq_nonneg q
    dsimp only [D] at hDup
    nlinarith only [hDup, hs, hq, abs_nonneg t, hMp]
  have hc : |c| ≤ M^2 := by
    calc
      |c| = |t| *(1/z.im) := by
        dsimp only [t]
        rw [abs_mul,abs_of_pos z.im_pos]
        field_simp
      _ ≤ M*M := mul_le_mul ht hz.2.2 (by positivity) hMp.le
      _ = M^2 := by ring
  have hd : |d| ≤ M+M^3 := by
    calc
      |d| = |q-c*z.re| := by dsimp only [q]; congr 1; ring
      _ ≤ |q| +|c*z.re| := abs_sub _ _
      _ = |q| +|c| *|z.re| := by rw [abs_mul]
      _ ≤ M+(M^2)*M := add_le_add hq (mul_le_mul hc hz.1 (abs_nonneg _) (sq_nonneg M))
      _ = M+M^3 := by ring
  have hcoord := coordinate_identities g z
  have haeq : (g 0 0 : ℝ) = w.re*c+w.im*q*(1/z.im) := by
    have hh : (g 0 0 : ℝ)*z.im = w.re*c*z.im+w.im*q := by
      simpa only [w,c,q,t,mul_assoc] using hcoord.2
    calc
      (g 0 0 : ℝ) = (w.re*c*z.im+w.im*q)/z.im := (eq_div_iff z.im_pos.ne').mpr hh
      _ = _ := by field_simp
  have ha : |(g 0 0 : ℝ)| ≤ 2*M^3 := by
    calc
      _ = |w.re*c+w.im*q*(1/z.im)| := congrArg abs haeq
      _ ≤ |w.re*c| +|w.im*q*(1/z.im)| := abs_add_le _ _
      _ = |w.re| *|c| +w.im*|q| *(1/z.im) := by
        simp only [abs_mul,abs_of_pos w.im_pos,abs_of_pos (one_div_pos.mpr z.im_pos)]
      _ ≤ M*M^2+(M*M)*M := add_le_add
        (mul_le_mul hw.1 hc (abs_nonneg _) hMp.le)
        (mul_le_mul (mul_le_mul hw.2.1 hq (abs_nonneg _) hMp.le) hz.2.2
          (by positivity) (by positivity))
      _ = 2*M^3 := by ring
  have hbeq : (g 0 1 : ℝ) = w.re*q-w.im*t-(g 0 0 : ℝ)*z.re := by
    dsimp only [w,q,t,c,d]
    linarith [hcoord.1]
  have hb : |(g 0 1 : ℝ)| ≤ M^2+3*M^4 := by
    calc
      _ = |w.re*q-w.im*t-(g 0 0 : ℝ)*z.re| := congrArg abs hbeq
      _ ≤ |w.re*q-w.im*t| +|(g 0 0 : ℝ)*z.re| := abs_sub _ _
      _ ≤ (|w.re*q| +|w.im*t|)+|(g 0 0 : ℝ)*z.re| := add_le_add_right (abs_sub _ _) _
      _ = (|w.re| *|q| +w.im*|t|)+|(g 0 0 : ℝ)| *|z.re| := by
        simp only [abs_mul,abs_of_pos w.im_pos]
      _ ≤ (M*M+M*M)+(2*M^3)*M := add_le_add
        (add_le_add (mul_le_mul hw.1 hq (abs_nonneg _) hMp.le)
          (mul_le_mul hw.2.1 ht (abs_nonneg _) hMp.le))
        (mul_le_mul ha hz.1 (abs_nonneg _) (by positivity))
      _ ≤ M^2+3*M^4 := by
        have hM2 : 1 ≤ M^2 := by nlinarith only [hM]
        nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM2)]
  exact ⟨ha,hb,hc,hd⟩

end
end InitialGap.PrincipalProperAction20261016
