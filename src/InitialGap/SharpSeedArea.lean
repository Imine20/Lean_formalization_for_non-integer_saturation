import InitialGap.SeedArea
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.SharpKernelCount20261016
open PositiveKernel20261016 AnalyticDensity20261016 CanonicalUnfolding20261016
open RadialRows20261016
noncomputable section
open Classical

/-- A parabolic strip is covered by rectangles with geometrically decreasing area.
The measure is the original hyperbolic measure, with no polar-coordinate input. -/
theorem parabolic_strip_area (s : Set ℍ) (hs : MeasurableSet s)
    (t c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hy : ∀ w ∈ s, c ≤ w.im)
    (hx : ∀ w ∈ s, (w.re-t)^2 ≤ B^2*(w.im/c)) :
    halfPlaneArea s ≤ ENNReal.ofReal (16*B/c) := by
  let box : ℕ → Set ℂ := fun n => Complex.measurableEquivRealProd.symm ''
    (Set.Icc (t-2*B*2^n) (t+2*B*2^n) ×ˢ Set.Ioi (c*4^n/2))
  have hcover : (fun z : ℍ => (z:ℂ)) '' s ⊆ ⋃ n, box n := by
    rintro v ⟨w,hw,rfl⟩
    have hratio : 1 ≤ w.im/c := (le_div_iff₀ hc).mpr (by simpa using hy w hw)
    obtain ⟨n,hnlo,hnhi⟩ := exists_nat_pow_near hratio (by norm_num : 1 < (4:ℝ))
    have hpow : (4:ℝ)^n = ((2:ℝ)^n)^2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have hwidth : |w.re-t| ≤ 2*B*2^n := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      have hupper : w.im/c ≤ 4*4^n := by simpa [pow_succ, mul_comm] using hnhi.le
      have hh := (hx w hw).trans (mul_le_mul_of_nonneg_left hupper (sq_nonneg B))
      rw [hpow] at hh
      nlinarith
    apply Set.mem_iUnion.mpr
    refine ⟨n, (w.re,w.im), ⟨?_,?_⟩, ?_⟩
    · exact ⟨by linarith [(abs_le.mp hwidth).1], by linarith [(abs_le.mp hwidth).2]⟩
    · change c*4^n/2 < w.im
      have hh : c*4^n ≤ w.im := by
        have := (le_div_iff₀ hc).mp hnlo
        nlinarith
      have hp : 0 < c*4^n := by positivity
      linarith
    · apply Complex.ext <;> rfl
  have hbox (n : ℕ) : (∫⁻ z in box n, areaWeight z) =
      ENNReal.ofReal (8*B/c) * (2⁻¹ : ℝ≥0∞)^n := by
    dsimp [box]
    rw [general_rectangle_area _ _ _ (by positivity)]
    rw [← ENNReal.ofReal_mul (by nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n])]
    have he : ((t+2*B*2^n)-(t-2*B*2^n))*(1/(c*4^n/2)) =
        (8*B/c)*(2⁻¹:ℝ)^n := by
      have hp : (4:ℝ)^n = (2:ℝ)^n*(2:ℝ)^n := by rw [← mul_pow]; norm_num
      rw [hp, inv_pow]
      field_simp
      <;> ring
    rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp only [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [halfPlaneArea_apply s hs]
  calc
    _ ≤ ∫⁻ z in ⋃ n, box n, areaWeight z := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ z in box n, areaWeight z := lintegral_iUnion_le _ _
    _ = ENNReal.ofReal (16*B/c) := by
      simp_rw [hbox]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The sharp linear bound for the actual cutoff seed, uniformly in its centre. -/
theorem cutoff_seed_area_linear {R : ℝ} (hR : 0 ≤ R) (z : ℍ) :
    (∫⁻ w, cutoffSeed R z w ∂halfPlaneArea) ≤ ENNReal.ofReal (64*(R+1)) := by
  let c := z.im/(2+4*R)
  have hc : 0 < c := by dsimp [c]; positivity
  let s := {w : ℍ | pointPair z w ≤ R}
  have hs : MeasurableSet s := measurableSet_le (pointPair_measurable z) measurable_const
  have he : cutoffSeed R z = s.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext w
    simp [cutoffSeed, radialSeed, s, Set.indicator_apply]
  rw [he, lintegral_indicator hs]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hbound := parabolic_strip_area s hs z.re c (4*(R+1)*c) hc (by positivity)
    (fun w hw => (cutoff_height_bounds hR z w hw).1) (by
      intro w hw
      have hh := (div_le_iff₀ (show 0 < 4*z.im*w.im by positivity)).mp hw
      rw [complex_dist_sq] at hh
      have hwidth : (w.re-z.re)^2 ≤ 4*R*z.im*w.im := by nlinarith [sq_nonneg (z.im-w.im)]
      have hcoef : 4*R*z.im ≤ 16*(R+1)^2*c := by
        dsimp [c]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (show 0 < 2+4*R by positivity)).mpr
        nlinarith [mul_nonneg hR z.im_pos.le, z.im_pos]
      have hfinal := hwidth.trans (mul_le_mul_of_nonneg_right hcoef w.im_pos.le)
      convert hfinal using 1 <;> field_simp <;> ring)
  convert hbound using 1
  congr 1
  field_simp
  <;> ring

theorem exists_cutoff_seed_area_linear : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → ∀ z : ℍ,
    (∫⁻ w, cutoffSeed R z w ∂halfPlaneArea) ≤ ENNReal.ofReal (C*(R+1)) :=
  ⟨64, by norm_num, fun _ hR z => cutoff_seed_area_linear hR z⟩
end
end InitialGap.SharpKernelCount20261016
