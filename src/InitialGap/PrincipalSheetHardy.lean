import InitialGap.PrincipalCompactCuspCore
import InitialGap.PrincipalIntegralSheetEnergy
import InitialGap.PrincipalCompactEnergy
import Rectangle

/-! Actual smooth quotient functions satisfy the per-sheet Hardy hypotheses.
The shifted rectangle uses the original quotient, original integral action and
original energy. Canonical measure conversion is a separate later theorem. -/
noncomputable section
open UpperHalfPlane Topology Set MeasureTheory
open scoped ContDiff
namespace InitialGap.PrincipalSheetHardy20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016
open PrincipalHyperbolicDifferential20261016 PrincipalSmoothAtlas20261016
open PrincipalCompactEnergy20261016 PrincipalIntegralSheetEnergy20261016
open PrincipalCompactCuspCore20261016

def stripCoordinate (p : ℝ × ℝ) : ℂ :=
  ((p.1 - 1/2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

@[simp] theorem stripCoordinate_im (p : ℝ × ℝ) : (stripCoordinate p).im = p.2 := by
  simp [stripCoordinate]

theorem stripCoordinate_continuous : Continuous stripCoordinate := by
  unfold stripCoordinate
  fun_prop

def sheetValue (N : ℕ) (f : PrincipalSurface N → ℝ) (g : IntegralGroup)
    (p : ℝ × ℝ) : ℝ := integralSheetLift N f g (stripCoordinate p)

def sheetVertical (N : ℕ) (f : PrincipalSurface N → ℝ) (g : IntegralGroup)
    (p : ℝ × ℝ) : ℝ := fderiv ℝ (integralSheetLift N f g) (stripCoordinate p) Complex.I

/-- Actual smoothness on every original integral sheet. -/
theorem integralSheetLift_contDiffAt (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (z : ℍ) :
    ContDiffAt ℝ ∞ (integralSheetLift N f g) (z : ℂ) := by
  have ht := hf (g⁻¹ • z)
  rw [← mobius_actual g⁻¹ z] at ht
  exact ht.comp (z : ℂ)
    ((complexMobius_contDiffAt g⁻¹ (z : ℂ) z.im_pos).restrict_scalars ℝ)

/-- The vertical curve has the genuine derivative I, not a supplied witness. -/
theorem stripCoordinate_vertical_hasDerivAt (x y : ℝ) :
    HasDerivAt (fun t : ℝ => stripCoordinate (x,t)) Complex.I y := by
  have ho : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
    convert (Complex.ofRealCLM.hasDerivAt (x := y)) using 1 <;> rfl
  convert (ho.mul_const Complex.I).const_add ((x-1/2 : ℝ) : ℂ) using 1 <;>
    first
    | rfl
    | (funext t; simp [stripCoordinate])
    | simp [stripCoordinate]

/-- The derivative used by Hardy is the actual scalar coordinate differential. -/
theorem sheetValue_vertical_hasDerivAt (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => sheetValue N f g (x,t))
      (sheetVertical N f g (x,y)) y := by
  let z : ℍ := ⟨stripCoordinate (x,y), by simpa using hy⟩
  have hd := (integralSheetLift_contDiffAt N f hf g z).differentiableAt (by simp)
  simpa only [Function.comp_def, sheetValue, sheetVertical] using
    hd.hasFDerivAt.comp_hasDerivAt y (stripCoordinate_vertical_hasDerivAt x y)

theorem sheetValue_continuousOn_rectangle (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (W a b : ℝ) (ha : 0 < a) :
    ContinuousOn (sheetValue N f g) ((Icc 0 W) ×ˢ (Icc a b)) := by
  intro p hp
  let z : ℍ := ⟨stripCoordinate p, by simpa using lt_of_lt_of_le ha hp.2.1⟩
  have hs : ContinuousAt (integralSheetLift N f g) (stripCoordinate p) := by
    simpa only [z, UpperHalfPlane.coe_mk] using
      (integralSheetLift_contDiffAt N f hf g z).continuousAt
  exact (hs.comp stripCoordinate_continuous.continuousAt).continuousWithinAt

theorem sheetVertical_continuousOn_rectangle (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (W a b : ℝ) (ha : 0 < a) :
    ContinuousOn (sheetVertical N f g) ((Icc 0 W) ×ˢ (Icc a b)) := by
  intro p hp
  let z : ℍ := ⟨stripCoordinate p, by simpa using lt_of_lt_of_le ha hp.2.1⟩
  have hd : ContinuousAt (fderiv ℝ (integralSheetLift N f g)) (stripCoordinate p) := by
    simpa only [z, UpperHalfPlane.coe_mk] using
      ((integralSheetLift_contDiffAt N f hf g z).fderiv_right
        (m := 0) (by simp)).continuousAt
  exact ((hd.clm_apply continuousAt_const).comp
    stripCoordinate_continuous.continuousAt).continuousWithinAt

/-- Exact evaluation on the original sheet at positive heights. -/
theorem sheetValue_eq_bundleMap (N : ℕ) (f : PrincipalSurface N → ℝ)
    (g : IntegralGroup) (p : ℝ × ℝ) (hp : 0 < p.2) :
    sheetValue N f g p = f (bundleMap N g ⟨stripCoordinate p, by simpa using hp⟩) := by
  let z : ℍ := ⟨stripCoordinate p, by simpa using hp⟩
  change scalarLift N f (complexMobius g⁻¹ (z : ℂ)) = _
  rw [mobius_actual]
  simp only [scalarLift, UpperHalfPlane.ofComplex_apply, bundleMap]
  rfl

/-- The actual vertical component is bounded by the ORIGINAL quotient energy. -/
theorem sheetVertical_sq_le_energy (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (p : ℝ × ℝ) (hp : 0 < p.2) :
    sheetVertical N f g p ^ 2 ≤
      energyDensity N f hf.differentiable
        (bundleMap N g ⟨stripCoordinate p, by simpa using hp⟩) / p.2^2 := by
  have h := integralSheetLift_vertical_sq_le N f hf.differentiable g
    ⟨stripCoordinate p, by simpa using hp⟩
  change (fderiv ℝ (integralSheetLift N f g) (stripCoordinate p) Complex.I)^2 ≤
    energyDensity N f hf.differentiable
      (bundleMap N g ⟨stripCoordinate p, by simpa using hp⟩) / (stripCoordinate p).im^2 at h
  simpa only [sheetVertical, stripCoordinate_im] using h

/-- ONE genuine endpoint precedes ALL integral sheets. Every analytic
hypothesis of the existing Hardy theorem is derived from the actual scalar. -/
theorem actual_sheet_rectangle_cutoff_tail (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) (Y : ℝ) (hY : 0 < Y) :
    ∃ B : ℝ, 0 < B ∧ 2*Y < B ∧ ∀ g : IntegralGroup,
      CuspHardy.rectangleIntegral 1 (2*Y) B (fun p => sheetValue N f g p ^ 2 / p.2^2) ≤
        8 * CuspHardy.rectangleIntegral 1 Y B (fun p => sheetVertical N f g p ^ 2) +
        32 * CuspHardy.cutoffC^2 *
          CuspHardy.rectangleIntegral 1 Y (2*Y) (fun p => sheetValue N f g p ^ 2 / p.2^2) := by
  obtain ⟨B,hB,hYB,hvanish⟩ := compact_support_common_endpoint N f hc Y
  refine ⟨B,hB,hYB,?_⟩
  intro g
  apply CuspHardy.rectangle_cutoff_tail 1 Y B (by norm_num) hY hYB.le
    (sheetValue N f g) (sheetVertical N f g)
    (sheetValue_continuousOn_rectangle N f hf g 1 Y B hY)
    (sheetVertical_continuousOn_rectangle N f hf g 1 Y B hY)
  · intro x _hx y hy
    exact sheetValue_vertical_hasDerivAt N f hf g x y (lt_of_lt_of_le hY hy.1)
  · intro x _hx
    rw [sheetValue_eq_bundleMap N f g (x,B) hB]
    exact hvanish g _ (by simp [UpperHalfPlane.im])

/-- The Euclidean Dirichlet density on the actual shifted sheet. -/
def sheetEuclideanEnergy (N : ℕ) (f : PrincipalSurface N → ℝ) (g : IntegralGroup)
    (p : ℝ × ℝ) : ℝ :=
  Complex.normSq (gradientCoordinates (fderiv ℝ (integralSheetLift N f g) (stripCoordinate p)))

/-- Original quotient energy divided by the actual height-squared. -/
def sheetEnergyRatio (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (g : IntegralGroup) (p : ℝ × ℝ) : ℝ :=
  energyDensity N f hf (bundleMap N g (UpperHalfPlane.ofComplex (stripCoordinate p))) / p.2^2

theorem sheetEnergyRatio_eq_euclidean (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (p : ℝ × ℝ) (hp : 0 < p.2) :
    sheetEnergyRatio N f hf.differentiable g p = sheetEuclideanEnergy N f g p := by
  let z : ℍ := ⟨stripCoordinate p, by simpa using hp⟩
  have hz : UpperHalfPlane.ofComplex (stripCoordinate p) = z := by
    simpa only [z, UpperHalfPlane.coe_mk] using UpperHalfPlane.ofComplex_apply z
  rw [sheetEnergyRatio, hz, ← integralSheetLift_energy N f hf.differentiable g z]
  simp only [cotangentNormSq, z, UpperHalfPlane.im, UpperHalfPlane.coe_mk,
    stripCoordinate_im, sheetEuclideanEnergy]
  field_simp [hp.ne']

theorem sheetEuclideanEnergy_continuousOn_rectangle (N : ℕ)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (g : IntegralGroup)
    (W a b : ℝ) (ha : 0 < a) :
    ContinuousOn (sheetEuclideanEnergy N f g) ((Icc 0 W) ×ˢ (Icc a b)) := by
  have hd : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (integralSheetLift N f g)
      (stripCoordinate p)) ((Icc 0 W) ×ˢ (Icc a b)) := by
    intro p hp
    let z : ℍ := ⟨stripCoordinate p, by simpa using lt_of_lt_of_le ha hp.2.1⟩
    have hc : ContinuousAt (fderiv ℝ (integralSheetLift N f g)) (stripCoordinate p) := by
      simpa only [z, UpperHalfPlane.coe_mk] using
        ((integralSheetLift_contDiffAt N f hf g z).fderiv_right (m := 0) (by simp)).continuousAt
    exact (hc.comp stripCoordinate_continuous.continuousAt).continuousWithinAt
  have h1 : ContinuousOn (fun p : ℝ × ℝ =>
      ((fderiv ℝ (integralSheetLift N f g) (stripCoordinate p) 1 : ℝ) : ℂ))
      ((Icc 0 W) ×ˢ (Icc a b)) :=
    Complex.continuous_ofReal.comp_continuousOn (hd.clm_apply continuousOn_const)
  have hI : ContinuousOn (fun p : ℝ × ℝ =>
      ((fderiv ℝ (integralSheetLift N f g) (stripCoordinate p) Complex.I : ℝ) : ℂ))
      ((Icc 0 W) ×ˢ (Icc a b)) :=
    Complex.continuous_ofReal.comp_continuousOn (hd.clm_apply continuousOn_const)
  convert Complex.continuous_normSq.comp_continuousOn
    (h1.add (hI.mul continuousOn_const)) using 1 <;>
    first
    | rfl
    | (funext p; rfl)

theorem sheetEnergyRatio_continuousOn_rectangle (N : ℕ)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (g : IntegralGroup)
    (W a b : ℝ) (ha : 0 < a) :
    ContinuousOn (sheetEnergyRatio N f hf.differentiable g) ((Icc 0 W) ×ˢ (Icc a b)) := by
  apply (sheetEuclideanEnergy_continuousOn_rectangle N f hf g W a b ha).congr
  intro p hp
  exact sheetEnergyRatio_eq_euclidean N f hf g p (lt_of_lt_of_le ha hp.2.1)

/-- The energy integral is the ORIGINAL quotient density, not a free certificate. -/
theorem rectangle_vertical_energy_le_original (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (g : IntegralGroup) (W a b : ℝ) (ha : 0 < a) :
    CuspHardy.rectangleIntegral W a b (fun p => sheetVertical N f g p ^ 2) ≤
      CuspHardy.rectangleIntegral W a b (sheetEnergyRatio N f hf.differentiable g) := by
  have hv := (sheetVertical_continuousOn_rectangle N f hf g W a b ha).pow 2
  have he := sheetEnergyRatio_continuousOn_rectangle N f hf g W a b ha
  unfold CuspHardy.rectangleIntegral
  apply setIntegral_mono_on
    (hv.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (he.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have hpos : 0 < p.2 := lt_of_lt_of_le ha hp.2.1
  have hz : UpperHalfPlane.ofComplex (stripCoordinate p) =
      (⟨stripCoordinate p, by simpa using hpos⟩ : ℍ) := by
    simpa only [UpperHalfPlane.coe_mk] using
      UpperHalfPlane.ofComplex_apply (⟨stripCoordinate p, by simpa using hpos⟩ : ℍ)
  simpa only [sheetEnergyRatio, hz, Pi.pow_apply] using sheetVertical_sq_le_energy N f hf g p hpos

/-- Actual per-sheet Hardy transfer with ONE endpoint before ALL sheets and the
ORIGINAL quotient energy on the right; constants are independent of N,f,g,Y. -/
theorem actual_sheet_original_energy_cutoff_tail (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (hc : HasCompactSupport f) (Y : ℝ) (hY : 0 < Y) :
    ∃ B : ℝ, 0 < B ∧ 2*Y < B ∧ ∀ g : IntegralGroup,
      CuspHardy.rectangleIntegral 1 (2*Y) B (fun p => sheetValue N f g p ^ 2 / p.2^2) ≤
        8 * CuspHardy.rectangleIntegral 1 Y B (sheetEnergyRatio N f hf.differentiable g) +
        32 * CuspHardy.cutoffC^2 *
          CuspHardy.rectangleIntegral 1 Y (2*Y) (fun p => sheetValue N f g p ^ 2 / p.2^2) := by
  obtain ⟨B,hB,hYB,htail⟩ := actual_sheet_rectangle_cutoff_tail N f hf hc Y hY
  refine ⟨B,hB,hYB,?_⟩
  intro g
  exact (htail g).trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (rectangle_vertical_energy_le_original N f hf g 1 Y B hY) (by norm_num : (0 : ℝ) ≤ 8)) le_rfl)

end InitialGap.PrincipalSheetHardy20261016
