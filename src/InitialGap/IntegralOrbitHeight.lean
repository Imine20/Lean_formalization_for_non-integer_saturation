import InitialGap.ActionCoordinates
import Mathlib.Algebra.Group.Int.Units

/-! A genuine uniform cusp-height bound for ALL integral translates of a
compact subset of the actual upper half plane. This is a support tool only;
no quotient compactness, spectral, or Dirichlet assertion is made. -/
namespace InitialGap.IntegralOrbitHeight20261016
open UpperHalfPlane
open scoped MatrixGroups
noncomputable section

/-- Integral determinant one forces the zero-lower-left branch to preserve height. -/
theorem im_eq_of_lowerLeft_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : g 1 0 = 0) (z : ℍ) : (g • z).im = z.im := by
  have hm : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    simpa [hc] using h
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using hm)
  rw [InitialGap.actual_im]
  rcases hd with hd | hd <;> simp [InitialGap.transformedHeight,hc,hd]

/-- Every actual integral group element obeys this bound, including parabolics. -/
theorem im_le_max (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    (g • z).im ≤ max z.im (1/z.im) := by
  by_cases hc : g 1 0 = 0
  · rw [im_eq_of_lowerLeft_zero g hc z]
    exact le_max_left _ _
  have hcI : (1 : ℤ) ≤ (g 1 0)^2 := by
    have h := sq_pos_of_ne_zero hc
    omega
  have hcR : (1 : ℝ) ≤ (g 1 0 : ℝ)^2 := by exact_mod_cast hcI
  have hden : z.im^2 ≤ ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2 +
      ((g 1 0 : ℝ)*z.im)^2 := by
    have h := mul_le_mul_of_nonneg_right hcR (sq_nonneg z.im)
    nlinarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))]
  calc
    (g • z).im = z.im/(((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2+
      ((g 1 0 : ℝ)*z.im)^2) := InitialGap.actual_im g z
    _ ≤ z.im/z.im^2 := div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos z.im_pos) hden
    _ = 1/z.im := by field_simp
    _ ≤ _ := le_max_right _ _

/-- Coordinate bounds give a level-independent bound on every integral orbit. -/
theorem im_le_max_of_bounds (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ)
    {a b : ℝ} (ha : 0 < a) (hlo : a ≤ z.im) (hhi : z.im ≤ b) :
    (g • z).im ≤ max b (1/a) :=
  (im_le_max g z).trans (max_le_max hhi (one_div_le_one_div_of_le ha hlo))

/-- Compactness supplies the bound itself; no compact-lift certificate is an input. -/
theorem compact_integral_orbit_height_bounded (K : Set ℍ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ),
      z ∈ K → (g • z).im ≤ B := by
  have hf : Continuous (fun z : ℍ => max z.im (1/z.im)) :=
    UpperHalfPlane.continuous_im.max
      (continuous_const.div UpperHalfPlane.continuous_im (fun z => z.im_pos.ne'))
  obtain ⟨B,hB⟩ := hK.bddAbove_image hf.continuousOn
  refine ⟨max B 1,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro g z hz
  exact (im_le_max g z).trans ((hB (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _))
end
end InitialGap.IntegralOrbitHeight20261016