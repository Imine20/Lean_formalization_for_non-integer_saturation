import InitialGap.PolarInjective
import InitialGap.AffineRadial
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open scoped ENNReal
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane MeasureTheory

local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _
local instance : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
  change NullSingletonClass ((volume : Measure ℝ).prod volume)
  infer_instance

@[measurability] theorem polarParameterDomain_measurable : MeasurableSet polarParameterDomain :=
  measurableSet_Ioi.prod measurableSet_Ioc

theorem polarAmbient_image : polarAmbient '' polarParameterDomain =
    upperCoordinateDomain \ {(0, 1)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨polarAmbient_mem_domain q, ?_⟩
    intro he
    have he' : polarAmbient q = (0, 1) := Set.mem_singleton_iff.mp he
    have hh : polarPoint q.1 q.2 = I := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact congrArg Prod.fst he'
      · exact congrArg Prod.snd he'
    have hd := polarPoint_dist hq.1.le q.2
    rw [hh, dist_self] at hd
    exact hq.1.ne' hd.symm
  · rintro ⟨hp, hn⟩
    let x : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
    have hx : x ≠ I := by
      intro he
      apply hn
      apply Set.mem_singleton_iff.mpr
      apply Prod.ext
      · exact congrArg UpperHalfPlane.re he
      · exact congrArg UpperHalfPlane.im he
    obtain ⟨t, θ, ht, hθ, he⟩ := polarPoint_coverage hx
    refine ⟨(t, θ), ⟨ht, hθ⟩, ?_⟩
    apply Prod.ext
    · exact congrArg UpperHalfPlane.re he
    · exact congrArg UpperHalfPlane.im he

/-- Genuine polar change of variables with the actual ambient area density.
The determinant is the Frechet determinant proved from coordinate derivatives. -/
theorem polarArea_image_change_variables (F : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in polarAmbient '' polarParameterDomain, ENNReal.ofReal (1 / p.2 ^ 2) * F p) =
      ∫⁻ q in polarParameterDomain, ENNReal.ofReal (sinh q.1) * F (polarAmbient q) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume polarParameterDomain_measurable
    (fun p _ => (polarAmbient_hasFDerivAt p.1 p.2).hasFDerivWithinAt) polarAmbient_injOn]
  apply setLIntegral_congr_fun polarParameterDomain_measurable
  intro p hp
  dsimp only
  have hd : (polarDifferential p.1 p.2).toLinearMap.det =
      -sinh p.1 / polarDenom p.1 p.2 ^ 2 := by
    rw [← polarAmbient_fderiv]
    exact polarAmbient_det p.1 p.2
  simp only [ContinuousLinearMap.det]
  rw [hd, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  change |-sinh p.1 / polarDenom p.1 p.2 ^ 2| * (1 / polarY p.1 p.2 ^ 2) = sinh p.1
  rw [← polarJacobian_eq]
  simpa only [div_eq_mul_inv, one_mul] using polar_density_cancel hp.1.le p.2

/-- The center omitted by the chart is a genuine Lebesgue null singleton. -/
theorem polarArea_change_variables (F : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in upperCoordinateDomain, ENNReal.ofReal (1 / p.2 ^ 2) * F p) =
      ∫⁻ q in polarParameterDomain, ENNReal.ofReal (sinh q.1) * F (polarAmbient q) := by
  rw [← polarArea_image_change_variables, polarAmbient_image]
  apply setLIntegral_congr
  have hn : ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ (0, 1) := by simp [ae_iff]
  filter_upwards [hn] with p hp
  apply propext
  change (p ∈ upperCoordinateDomain) ↔ (p ∈ upperCoordinateDomain ∧ p ∉ {(0, 1)})
  simp [hp]

end InitialGap.SphericalMultiplier20261016
