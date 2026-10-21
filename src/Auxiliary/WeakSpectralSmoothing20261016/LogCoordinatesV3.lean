import Auxiliary.WeakSpectralSmoothing20261016.JointLocalFiniteV2
import Auxiliary.WeakSpectralSmoothing20261016.SeedSymmetryV2
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory UpperHalfPlane Filter Topology
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016

def logPlane (p : ℝ × ℝ) : ℍ :=
  ⟨⟨p.1, Real.exp p.2⟩, Real.exp_pos _⟩

@[simp] lemma logPlane_re (p : ℝ × ℝ) : (logPlane p).re = p.1 := rfl
@[simp] lemma logPlane_im (p : ℝ × ℝ) : (logPlane p).im = Real.exp p.2 := rfl

def logCoordinates : ℍ ≃ₜ ℝ × ℝ where
  toFun z := (z.re, Real.log z.im)
  invFun := logPlane
  left_inv z := by
    apply UpperHalfPlane.ext_re_im
    · rfl
    · exact Real.exp_log z.im_pos
  right_inv p := by
    change (p.1, Real.log (Real.exp p.2)) = p
    simp
  continuous_toFun := UpperHalfPlane.continuous_re.prodMk
    (UpperHalfPlane.continuous_im.log (fun z => ne_of_gt z.im_pos))
  continuous_invFun := by
    rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
    change Continuous (fun p : ℝ × ℝ => (⟨p.1,Real.exp p.2⟩ : ℂ))
    have he : (fun p : ℝ × ℝ => (⟨p.1, Real.exp p.2⟩ : ℂ)) =
        fun p => (p.1 : ℂ) + (Real.exp p.2 : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
    rw [he]
    fun_prop

/-- Smooth normalized seed in global logarithmic coordinates. The mass is a true constant. -/
lemma logSeed_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normalizedSeed R (logPlane p.1) (logPlane p.2)) := by
  have hs : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      jointAmbientSeed R ((p.1.1,Real.exp p.1.2),(p.2.1,Real.exp p.2.2))) := by
    apply Real.smoothTransition.contDiff.comp
    apply contDiff_const.sub
    apply ContDiff.div_const
    apply ContDiff.div
    · fun_prop
    · fun_prop
    · intro p
      positivity
  have he : (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normalizedSeed R (logPlane p.1) (logPlane p.2)) =
      fun p => jointAmbientSeed R ((p.1.1,Real.exp p.1.2),(p.2.1,Real.exp p.2.2)) /
        (∫ w, smoothSeed R I w ∂halfPlaneArea) := by
    funext p
    rw [normalizedSeed, seed_mass_center]
    congr 1
    exact (jointAmbientSeed_actual R (logPlane p.1) (logPlane p.2)).symm
  rw [he]
  exact hs.div_const _

#print axioms logSeed_contDiff
end Auxiliary.WeakSpectralSmoothing20261016
