import GraphInterpolation.CuspSeparation

/-!
# Fixed-rectangle integral transporters are central

SOURCE_NOT_COMPILED: complete proof-source preparation only. No elaboration,
native success, axiom output, or proof acceptance is claimed here. The group is
actual SL2(Z), so these level-independent geometric statements apply before
any original congruence modulus is selected. No geometric certificate, seed
existence, transfer estimate, or spectral premise is used.
-/

namespace GraphInterpolation.ConcreteRectangleV2

open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups

/-- The same fixed lower patch, independent of epsilon and of every level. -/
def lowerRectangle : Set ℍ :=
  {z | abs z.re < (1 / 8 : ℝ) ∧ 2 < z.im ∧ z.im < 3}

/-- A strip containing the support of the proposed explicit compact seed. -/
def seedStrip : Set ℍ :=
  {z | abs z.re ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ z.im}

/-- A genuine integral parabolic acts horizontally by the integer b*d. -/
theorem parabolic_re_eq_add_entry_product (g : IntegralGroup)
    (hc : g 1 0 = 0) (z : ℍ) :
    (g • z).re = z.re + ((g 0 1 * g 1 1 : ℤ) : ℝ) := by
  have had : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    simpa [hc] using h
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using had)
  rcases hd with hd | hd
  · have ha : g 0 0 = 1 := by simpa [hd] using had
    rw [InitialGap.actual_re]
    simp [InitialGap.horizontalImage, InitialGap.denominatorSq, hc, hd, ha]
  · have ha : g 0 0 = -1 := by
      have hneg : -g 0 0 = 1 := by simpa only [hd, mul_neg_one] using had
      omega
    rw [InitialGap.actual_re]
    simp [InitialGap.horizontalImage, InitialGap.denominatorSq, hc, hd, ha]
    ring

/-- Once both off-diagonal entries vanish, determinant one leaves exactly ±I. -/
theorem off_diagonal_zero_is_central (g : IntegralGroup)
    (hc : g 1 0 = 0) (hb : g 0 1 = 0) : g = 1 ∨ g = -1 := by
  have had : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    simpa [hc] using h
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using had)
  rcases hd with hd | hd
  · have ha : g 0 0 = 1 := by simpa [hd] using had
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · have ha : g 0 0 = -1 := by
      have hneg : -g 0 0 = 1 := by simpa only [hd, mul_neg_one] using had
      omega
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- Every actual integral transporter from the fixed patch into the seed strip is central. -/
theorem fixed_rectangle_transporter_is_central (g : IntegralGroup) (z : ℍ)
    (hz : z ∈ lowerRectangle) (hgz : g • z ∈ seedStrip) : g = 1 ∨ g = -1 := by
  change abs z.re < (1 / 8 : ℝ) ∧ 2 < z.im ∧ z.im < 3 at hz
  change abs (g • z).re ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ (g • z).im at hgz
  have hc : g 1 0 = 0 := by
    by_contra hne
    have hheight := GraphInterpolation.nonparabolic_height_le g hne z
    have hinv : 1 / z.im < (3 / 4 : ℝ) :=
      (div_lt_iff₀ z.im_pos).mpr (by nlinarith [hz.2.1])
    linarith [hgz.2]
  have htranslation := parabolic_re_eq_add_entry_product g hc z
  have hzre := abs_lt.mp hz.1
  have hgre := abs_le.mp hgz.1
  have hmR : (-1 : ℝ) < ((g 0 1 * g 1 1 : ℤ) : ℝ) ∧
      ((g 0 1 * g 1 1 : ℤ) : ℝ) < 1 := by
    constructor <;> linarith
  have hmZ : (-1 : ℤ) < g 0 1 * g 1 1 ∧ g 0 1 * g 1 1 < 1 := by
    exact_mod_cast hmR
  have hproduct : g 0 1 * g 1 1 = 0 := by omega
  have hdne : g 1 1 ≠ 0 := by
    intro hd0
    have h := g.property
    rw [Matrix.det_fin_two] at h
    simp [hc, hd0] at h
  have hb : g 0 1 = 0 := (mul_eq_zero.mp hproduct).resolve_right hdne
  exact off_diagonal_zero_is_central g hc hb

end GraphInterpolation.ConcreteRectangleV2
