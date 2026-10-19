import GraphInterpolation.ConcreteRectangleV2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Actual hyperbolic mass of the fixed lower rectangle

SOURCE_NOT_COMPILED: complete proof-source preparation only. These are actual
area calculations for the original halfPlaneArea measure and the fixed open
rectangle. No seed, norm/energy transfer, spectral, or geometric certificate
premise is used. No native execution or axiom output is claimed here.
-/

namespace GraphInterpolation.ConcreteRectangleMassV4

open Set MeasureTheory UpperHalfPlane
open InitialGap.AnalyticDensity20261016 ConcreteRectangleV2
open scoped ENNReal

noncomputable section

/-- The exact nonnegative vertical integral on the actual open band from2 to3. -/
theorem vertical_band_inv_sq_lintegral :
    (∫⁻ y : ℝ in Ioo (2 : ℝ) 3, ENNReal.ofReal (1 / y ^ 2)) =
      ENNReal.ofReal (1 / 6 : ℝ) := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 2)
  have he : (fun y : ℝ => y ^ (-2 : ℝ)) = (fun y => 1 / y ^ 2) := by
    funext y
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast]
    norm_num [zpow_ofNat]
  rw [he] at hi
  have hib : IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ioo (2 : ℝ) 3) volume :=
    hi.mono_set (fun y hy => hy.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hib
    (ae_of_all _ (fun _ => by positivity))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (2 : ℝ) ≤ 3 by norm_num)]
  have hz : (0 : ℝ) ∉ uIcc (2 : ℝ) 3 := by
    norm_num [uIcc_of_le (show (2 : ℝ) ≤ 3 by norm_num)]
  have hp := _root_.integral_rpow (a := (2 : ℝ)) (b := (3 : ℝ))
    (r := (-2 : ℝ)) (Or.inr ⟨by norm_num, hz⟩)
  rw [he] at hp
  convert hp using 1
  norm_num [Real.rpow_neg_one]

/-- Exact scalar hyperbolic area: horizontal width1/4 times vertical mass1/6. -/
theorem lowerRectangle_area :
    halfPlaneArea lowerRectangle = ENNReal.ofReal (1 / 24 : ℝ) := by
  have hm : MeasurableSet lowerRectangle := by
    unfold lowerRectangle
    exact ((isOpen_lt UpperHalfPlane.continuous_re.abs continuous_const).inter
      ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const))).measurableSet
  rw [halfPlaneArea_apply _ hm]
  have he : (fun z : ℍ => (z : ℂ)) '' lowerRectangle =
      Complex.measurableEquivRealProd.symm ''
        (Ioo (-(1 / 8 : ℝ)) (1 / 8) ×ˢ Ioo (2 : ℝ) 3) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change abs w.re < (1 / 8 : ℝ) ∧ 2 < w.im ∧ w.im < 3 at hw
      refine ⟨(w.re, w.im), ⟨abs_lt.mp hw.1, hw.2⟩, ?_⟩
      apply Complex.ext <;> rfl
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      let w : ℍ := ⟨(⟨x, y⟩ : ℂ), by change 0 < y; linarith [hxy.2.1]⟩
      refine ⟨w, ?_, rfl⟩
      change abs x < (1 / 8 : ℝ) ∧ 2 < y ∧ y < 3
      exact ⟨abs_lt.mpr hxy.1, hxy.2⟩
  rw [he, ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫⁻ p : ℝ × ℝ in
      Ioo (-(1 / 8 : ℝ)) (1 / 8) ×ˢ Ioo (2 : ℝ) 3,
      ENNReal.ofReal (1 / p.2 ^ 2) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  change (∫⁻ _x : ℝ in Ioo (-(1 / 8 : ℝ)) (1 / 8),
    ∫⁻ y : ℝ in Ioo (2 : ℝ) 3, ENNReal.ofReal (1 / y ^ 2)) =
      ENNReal.ofReal (1 / 24 : ℝ)
  rw [vertical_band_inv_sq_lintegral]
  norm_num [Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  norm_num

/-- The exact real constant proposed for the transfer lower bound. -/
theorem lowerRectangle_area_toReal :
    (halfPlaneArea lowerRectangle).toReal = (1 / 24 : ℝ) := by
  rw [lowerRectangle_area]
  exact ENNReal.toReal_ofReal (by norm_num)

/-- Positivity follows from the exact area, not a supplied lower-mass witness. -/
theorem lowerRectangle_area_pos : 0 < halfPlaneArea lowerRectangle := by
  rw [lowerRectangle_area]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

end
end GraphInterpolation.ConcreteRectangleMassV4
