import InitialGap.CanonicalBoundary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

lemma tail_area (c : ℝ) (hc : 0 < c) :
    (∫⁻ y : ℝ in Set.Ioi c, ENNReal.ofReal (1 / y^2)) = ENNReal.ofReal (1/c) := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc
  have he : (fun y : ℝ => y ^ (-2 : ℝ)) = (fun y : ℝ => 1 / y^2) := by
    funext y
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast]
    norm_num [zpow_ofNat]
  rw [he] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (by intro y; positivity))]
  have hv := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc
  rw [he] at hv
  rw [hv]
  congr 1
  norm_num [Real.rpow_neg_one]

lemma rectangle_area (c : ℝ) (hc : 0 < c) :
    (∫⁻ z in Complex.measurableEquivRealProd.symm ''
      (Set.Icc (-(1/2 : ℝ)) (1/2) ×ˢ Set.Ioi c), areaWeight z) = ENNReal.ofReal (1/c) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫⁻ p : ℝ × ℝ in Set.Icc (-(1/2 : ℝ)) (1/2) ×ˢ Set.Ioi c,
    ENNReal.ofReal (1 / p.2^2) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [Prod.snd]
  rw [tail_area c hc]
  norm_num [Real.volume_Icc]

/-- A concrete finite upper bound for actual modular hyperbolic area. -/
theorem modular_area_le_two : halfPlaneArea ModularGroup.fd ≤ 2 := by
  rw [halfPlaneArea_apply _ modularFD_measurable]
  calc
    _ ≤ ∫⁻ z in Complex.measurableEquivRealProd.symm ''
        (Set.Icc (-(1/2 : ℝ)) (1/2) ×ˢ Set.Ioi (1/2)), areaWeight z := by
      apply lintegral_mono_set
      rintro w ⟨z,hz,rfl⟩
      refine ⟨(z.re,z.im), ⟨abs_le.mp hz.2, ?_⟩, ?_⟩
      · change (1/2 : ℝ) < z.im
        have hh := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
        have hp := z.im_pos
        nlinarith
      · apply Complex.ext <;> rfl
    _ = 2 := by rw [rectangle_area _ (by norm_num)]; norm_num

/-- A concrete positive lower bound; no finiteness or positivity certificate premise. -/
theorem one_le_modular_area : 1 ≤ halfPlaneArea ModularGroup.fd := by
  rw [halfPlaneArea_apply _ modularFD_measurable]
  calc
    1 = ∫⁻ z in Complex.measurableEquivRealProd.symm ''
        (Set.Icc (-(1/2 : ℝ)) (1/2) ×ˢ Set.Ioi 1), areaWeight z := by
      rw [rectangle_area _ (by norm_num)]; norm_num
    _ ≤ _ := by
      apply lintegral_mono_set
      rintro w ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      refine ⟨UpperHalfPlane.mk ⟨x,y⟩ (by exact lt_trans zero_lt_one hy), ?_, rfl⟩
      change 1 < y at hy
      constructor
      · change 1 ≤ x*x+y*y
        nlinarith [sq_nonneg x]
      · exact abs_le.mpr hx

end
end InitialGap.CanonicalUnfolding20261016
