import InitialGap.CanonicalMultiplicity
import InitialGap.MatrixCount

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

/-- Actual principal levels at least three exclude the ineffective central matrix. -/
theorem minus_one_not_principal (N : ℕ) (hN : 3 ≤ N) :
    (-1 : IntegralGroup) ∉ CongruenceSubgroup.Gamma N := by
  intro hg
  have ht := Density20261016.principal_trace N (-1) hg
  norm_num at ht
  have hNs : (9 : ℤ) ≤ (N : ℤ)^2 := by
    have : (3 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hd := Int.le_of_dvd (by norm_num : (0 : ℤ) < 4) ht
  omega

/-- Freeness on the modular interior follows from the actual central overlap theorem. -/
theorem principal_interior_free (N : ℕ) (hN : 3 ≤ N)
    (h : CongruenceSubgroup.Gamma N) {z : ℍ} (hz : z ∈ ModularGroup.fdo)
    (hfix : h • z = z) : h = 1 := by
  have hi : h.val • z ∈ ModularGroup.fdo := by
    change h • z ∈ ModularGroup.fdo
    rw [hfix]; exact hz
  rcases interior_matrix_unique hz hi with he | he
  · exact Subtype.ext he
  · exact False.elim (minus_one_not_principal N hN (he ▸ h.property))

/-- There are no nonidentity elliptic stabilizers anywhere on the actual principal surface. -/
theorem principal_action_free (N : ℕ) (hN : 3 ≤ N)
    (h : CongruenceSubgroup.Gamma N) (z : ℍ) (hfix : h • z = z) : h = 1 := by
  let g : IntegralGroup := h.val
  have hden : (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    have hr := congrArg Complex.re he
    simp at hi hr
    have hc : (g 1 0 : ℝ) = 0  := by exact_mod_cast hi.resolve_right z.im_pos.ne'
    have hd : (g 1 1 : ℝ) = 0 := by simpa [hc] using hr
    have hh := InitialGap.integral_det g
    rw [hc,hd] at hh
    norm_num at hh
  have he : complexMobius g z = (z : ℂ) := by
    rw [mobius_actual]; exact congrArg (fun w : ℍ => (w : ℂ)) hfix
  change ((g 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) /
    ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) = (z : ℂ) at he
  have heq := (div_eq_iff hden).mp he
  have hi := congrArg Complex.im heq
  have hr := congrArg Complex.re heq
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re, mul_zero, sub_zero] at hi hr
  change (g 0 0 : ℝ) * z.im = z.re * ((g 1 0 : ℝ) * z.im) +
    z.im * ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) at hi
  change (g 0 0 : ℝ) * z.re + (g 0 1 : ℝ) =
    z.re * ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) - z.im * ((g 1 0 : ℝ) * z.im) at hr
  have hid : (g 0 0 : ℝ) - (g 1 1 : ℝ) = 2 * (g 1 0 : ℝ) * z.re := by
    nlinarith [z.im_pos]
  have hb : (g 0 1 : ℝ) = -(g 1 0 : ℝ) * (z.re^2 + z.im^2) := by
    linear_combination hr - z.re * hid
  have hdet := InitialGap.integral_det g
  have hquad : ((g 0 0 : ℝ) + (g 1 1 : ℝ))^2 +
      4 * (g 1 0 : ℝ)^2 * z.im^2 = 4 := by
    linear_combination 4 * hdet +
      ((g 0 0 : ℝ) - (g 1 1 : ℝ) + 2 * (g 1 0 : ℝ) * z.re) * hid + 4 * (g 1 0 : ℝ) * hb
  have ht : -2 ≤ g 0 0 + g 1 1 ∧ g 0 0 + g 1 1 ≤ 2 := by
    have hh : -2 ≤ (g 0 0 : ℝ) + (g 1 1 : ℝ) ∧ (g 0 0 : ℝ) + (g 1 1 : ℝ) ≤ 2 := by
      constructor <;> nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.im)]
    exact_mod_cast hh
  have hdiv := Density20261016.principal_trace N g h.property
  have hNs : (9 : ℤ) ≤ (N : ℤ)^2 := by
    have : (3 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have htrace : g 0 0 + g 1 1 = 2 := by
    obtain ⟨k,hk⟩ := hdiv
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk' | hk' | hk'
      · have : k ≤ -1 := by omega
        nlinarith
      · exact hk'
      · have : 1 ≤ k := by omega
        nlinarith
    rw [hk0] at hk; omega
  have htraceR : (g 0 0 : ℝ) + (g 1 1 : ℝ) = 2 := by exact_mod_cast htrace
  have hc : (g 1 0 : ℝ) = 0 := by
    rw [htraceR] at hquad
    have hh : ((g 1 0 : ℝ) * z.im)^2 = 0 := by nlinarith only [hquad]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hh)).resolve_right z.im_pos.ne'
  have ha : (g 0 0 : ℝ) = 1 := by rw [hc] at hid; nlinarith only [hid,htraceR]
  have hd : (g 1 1 : ℝ) = 1 := by linarith
  have hb0 : (g 0 1 : ℝ) = 0 := by rw [hc] at hb; simpa using hb
  apply Subtype.ext
  change g = 1
  have ha' : g 0 0 = 1 := by exact_mod_cast ha
  have hb' : g 0 1 = 0 := by exact_mod_cast hb0
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 1 := by exact_mod_cast hd
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha',hb',hc',hd']

end
end InitialGap.CanonicalUnfolding20261016
