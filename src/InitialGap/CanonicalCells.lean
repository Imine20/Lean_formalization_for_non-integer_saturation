import InitialGap.PrincipalBundle

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

/-- Interior cell overlap is exactly the ineffective centre, not just equality of points. -/
theorem interior_matrix_unique {z : ℍ} {g : IntegralGroup}
    (hz : z ∈ ModularGroup.fdo) (hg : g • z ∈ ModularGroup.fdo) :
    g = 1 ∨ g = -1 := by
  have hc := ModularGroup.c_eq_zero hz hg
  have hfix := ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo hz hg
  have had : g 0 0 * g 1 1 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, hc] at h
    simpa using h
  have hb : g 0 1 = 0 := by
    obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    have hn0 := ModularGroup.eq_zero_of_mem_fdo_of_T_zpow_mem_fdo hz (hn z ▸ hg)
    have he : g • z = z := by simpa [hn0] using hn z
    have hec := congrArg (fun w : ℍ => (w : ℂ)) he
    change ((g • z : ℍ) : ℂ) = (z : ℂ) at hec
    rw [← mobius_actual] at hec
    change ((g 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) /
      ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) = (z : ℂ) at hec
    have hd : (g 1 1 : ℂ) ≠ 0 := by
      exact_mod_cast (right_ne_zero_of_mul_eq_one had)
    simp only [hc, Int.cast_zero, zero_mul, zero_add] at hec
    have hh := (div_eq_iff hd).mp hec
    have hi := congrArg Complex.im hh
    have hr := congrArg Complex.re hh
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re, mul_zero, sub_zero] at hi hr
    change (g 0 0 : ℝ) * z.im = z.im * (g 1 1 : ℝ) at hi
    change (g 0 0 : ℝ) * z.re + (g 0 1 : ℝ) = z.re * (g 1 1 : ℝ) at hr
    have hae : (g 0 0 : ℝ) = (g 1 1 : ℝ) := by nlinarith [z.im_pos]
    have hb' : (g 0 1 : ℝ) = 0 := by rw [hae] at hr; nlinarith
    exact_mod_cast hb'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

lemma modularInterior_measurable : MeasurableSet ModularGroup.fdo :=
  ((isOpen_lt continuous_const
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
    (isOpen_lt UpperHalfPlane.continuous_re.abs continuous_const)).measurableSet

lemma minus_one_action (z : ℍ) : (-1 : IntegralGroup) • z = z := by
  rw [ModularGroup.SL_neg_smul, one_smul]

end
end InitialGap.CanonicalUnfolding20261016
