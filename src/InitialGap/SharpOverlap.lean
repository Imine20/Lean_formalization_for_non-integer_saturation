import InitialGap.SharpSeedArea
import InitialGap.Convolution

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups BigOperators
namespace InitialGap.SharpKernelCount20261016
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016
noncomputable section
open Classical

/-- The overlap of the original two indicator seeds, with the original measure. -/
def seedOverlap (R : ℝ) (z w : ℍ) : ℝ≥0∞ :=
  ∫⁻ x, cutoffSeed R z x * cutoffSeed R w x ∂halfPlaneArea

lemma seedOverlap_comm (R : ℝ) (z w : ℍ) : seedOverlap R z w = seedOverlap R w z := by
  unfold seedOverlap
  simp_rw [mul_comm]

lemma seedOverlap_measure (R : ℝ) (z w : ℍ) : seedOverlap R z w =
    halfPlaneArea {x | pointPair z x ≤ R ∧ pointPair w x ≤ R} := by
  have hs : MeasurableSet {x | pointPair z x ≤ R ∧ pointPair w x ≤ R} :=
    (measurableSet_le (pointPair_measurable z) measurable_const).inter
      (measurableSet_le (pointPair_measurable w) measurable_const)
  have he : (fun x => cutoffSeed R z x * cutoffSeed R w x) =
      {x | pointPair z x ≤ R ∧ pointPair w x ≤ R}.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    simp only [cutoffSeed, radialSeed, Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs <;> simp_all
  rw [seedOverlap, he, lintegral_indicator hs]
  simp

lemma cutoff_horizontal_sq {R : ℝ} (z x : ℍ) (h : pointPair z x ≤ R) :
    (x.re-z.re)^2 ≤ 4*R*z.im*x.im := by
  have hh := (div_le_iff₀ (show 0 < 4*z.im*x.im by positivity)).mp h
  rw [complex_dist_sq] at hh
  nlinarith [sq_nonneg (z.im-x.im)]

/-- An arbitrary proved lower height on the intersection gives a quadratic bound. -/
lemma seedOverlap_sq_height {R : ℝ} (hR : 0 ≤ R) (z w : ℍ)
    (c : ℝ) (hc : 0 < c)
    (hy : ∀ x : ℍ, pointPair z x ≤ R → pointPair w x ≤ R → c ≤ x.im) :
    (seedOverlap R z w).toReal ^ 2 * c ≤ 1024*R*z.im := by
  let s := {x : ℍ | pointPair z x ≤ R ∧ pointPair w x ≤ R}
  have hs : MeasurableSet s :=
    (measurableSet_le (pointPair_measurable z) measurable_const).inter
      (measurableSet_le (pointPair_measurable w) measurable_const)
  have hsqrt : Real.sqrt (R*z.im*c)^2 = R*z.im*c := Real.sq_sqrt (by positivity)
  have hb := parabolic_strip_area s hs z.re c (2*Real.sqrt (R*z.im*c)) hc (by positivity)
    (fun x hx => hy x hx.1 hx.2) (by
      intro x hx
      have hh := cutoff_horizontal_sq z x hx.1
      convert hh using 1
      field_simp
      nlinarith [hsqrt])
  rw [← seedOverlap_measure] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  have hnon : 0 ≤ (seedOverlap R z w).toReal := ENNReal.toReal_nonneg
  have hm : (seedOverlap R z w).toReal*c ≤ 32*Real.sqrt (R*z.im*c) := by
    have := (le_div_iff₀ hc).mp hr
    nlinarith
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ (seedOverlap R z w).toReal*c)
    (by positivity : 0 ≤ 32*Real.sqrt (R*z.im*c))).mpr hm
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith [hsqrt]

lemma seedOverlap_vertical {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    (seedOverlap R z w).toReal ^ 2 * w.im ≤ 4096*(R+1)^2*z.im := by
  let A := 2+4*R
  have hA : 0 < A := by dsimp [A]; positivity
  have h := seedOverlap_sq_height hR z w (w.im/A) (by positivity)
    (fun x hz hw => (cutoff_height_bounds hR w x hw).1)
  have hmul := mul_le_mul_of_nonneg_right h hA.le
  have hc : w.im/A*A = w.im := div_mul_cancel₀ _ hA.ne'
  have hsmall : 1024*R*A ≤ 4096*(R+1)^2 := by dsimp [A]; nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hsmall z.im_pos.le
  nlinarith [hc]

lemma seedOverlap_horizontal {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) (hzw : z.im ≤ w.im) :
    (seedOverlap R z w).toReal * |z.re-w.re| ≤ 128*R*Real.sqrt (z.im*w.im) := by
  let J := (seedOverlap R z w).toReal
  let D := |z.re-w.re|
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := abs_nonneg _
  have hroot : Real.sqrt (z.im*w.im)^2 = z.im*w.im := Real.sq_sqrt (by positivity)
  by_cases hD0 : D=0
  · change J*D ≤ _
    rw [hD0, mul_zero]
    positivity
  have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
  by_cases hR0 : R=0
  · have h := seedOverlap_sq_height hR z w (z.im/(2+4*R)) (by positivity)
      (fun x hz hw => (cutoff_height_bounds hR z x hz).1)
    have hc : 0 < z.im/(2+4*R) := by positivity
    have hsq : J^2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by
      simpa only [J, hR0, mul_zero, zero_mul, mul_comm] using h)
    have he : J=0 := by nlinarith [sq_nonneg J]
    change J*D ≤ _
    rw [he, zero_mul, hR0]
    simp
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let c := D^2/(16*R*w.im)
  have hc : 0 < c := by dsimp [c]; positivity
  have h := seedOverlap_sq_height hR z w c hc (by
    intro x hz hw
    have hz' := cutoff_horizontal_sq z x hz
    have hw' := cutoff_horizontal_sq w x hw
    have hdiff : D^2 ≤ 2*((x.re-z.re)^2+(x.re-w.re)^2) := by
      dsimp [D]
      rw [sq_abs]
      nlinarith [sq_nonneg ((x.re-z.re)+(x.re-w.re))]
    have hmul := mul_le_mul_of_nonneg_right hzw (show 0 ≤ 8*R*x.im by positivity)
    dsimp [c]
    apply (div_le_iff₀ (by positivity : 0 < 16*R*w.im)).mpr
    nlinarith)
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 16*R*w.im by positivity)
  have he : c*(16*R*w.im)=D^2 := div_mul_cancel₀ _ (by positivity)
  have hs : (J*D)^2 ≤ (128*R*Real.sqrt (z.im*w.im))^2 := by
    rw [mul_assoc, he] at hh
    calc
      (J*D)^2 = J^2*D^2 := by ring
      _ ≤ 1024*R*z.im*(16*R*w.im) := hh
      _ = (128*R*Real.sqrt (z.im*w.im))^2 := by
        rw [mul_pow, hroot]
        ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

/-- Reciprocal decay for the actual geometric overlap, with a universal constant. -/
theorem seedOverlap_reciprocal {R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    (seedOverlap R z w).toReal ≤ 128*(R+1)/Real.sqrt (pointPair z w+1) := by
  wlog hzw : z.im ≤ w.im generalizing z w
  · rw [seedOverlap_comm, pointPair_symm]
    exact this w z (le_of_not_ge hzw)
  let J := (seedOverlap R z w).toReal
  let D := |z.re-w.re|
  let S := Real.sqrt (z.im*w.im)
  let T := Real.sqrt (pointPair z w+1)
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := abs_nonneg _
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hT : 0 < T := Real.sqrt_pos.mpr (by linarith [pointPair_nonneg z w])
  have hSsq : S^2 = z.im*w.im := Real.sq_sqrt (by positivity)
  have hTsq : T^2 = pointPair z w+1 := Real.sq_sqrt (by linarith [pointPair_nonneg z w])
  have hvert := seedOverlap_vertical hR z w
  have hJw : J*w.im ≤ 64*(R+1)*S := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh := mul_le_mul_of_nonneg_right hvert w.im_pos.le
    dsimp [J,S] at *
    nlinarith [hSsq]
  have hJz : J*z.im ≤ 64*(R+1)*S :=
    (mul_le_mul_of_nonneg_left hzw hJ).trans hJw
  have hJD := seedOverlap_horizontal hR z w hzw
  have hpair : 4*z.im*w.im*(pointPair z w+1) = D^2+(z.im+w.im)^2 := by
    dsimp [pointPair,D]
    rw [complex_dist_sq, sq_abs]
    field_simp
    <;> ring
  have hnorm : 2*S*T ≤ D+z.im+w.im := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [hSsq,hTsq, mul_nonneg hD (show 0 ≤ z.im+w.im by positivity)]
  have hm := mul_le_mul_of_nonneg_left hnorm hJ
  have htotal : J*T ≤ 128*(R+1) := by
    have hh : J*(2*S*T) ≤ 256*(R+1)*S := by
      dsimp [J,D,S] at *
      nlinarith
    apply (mul_le_mul_iff_right₀ hS).mp
    nlinarith
  exact (le_div_iff₀ hT).mpr htotal

theorem exists_seedOverlap_reciprocal : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℝ, 0 ≤ R → ∀ z w : ℍ,
      (seedOverlap R z w).toReal ≤ C*(R+1)/Real.sqrt (pointPair z w+1) :=
  ⟨128, by norm_num, fun _ hR z w => seedOverlap_reciprocal hR z w⟩

end
end InitialGap.SharpKernelCount20261016
