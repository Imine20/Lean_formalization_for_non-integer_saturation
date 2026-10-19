import Auxiliary.WeakSpectralSmoothing20261016.RadialSeedV1

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016

/-- Positivity is derived from the actual area density and open embedding. -/
lemma halfPlaneArea_open_pos (s : Set ℍ) (hs : IsOpen s) (hne : s.Nonempty) :
    0 < halfPlaneArea s := by
  rw [halfPlaneArea_apply s hs.measurableSet]
  have hm : Measurable areaWeight := by unfold areaWeight; fun_prop
  rw [setLIntegral_pos_iff hm]
  have he : Function.support areaWeight ∩ (fun z : ℍ => (z : ℂ)) '' s =
      (fun z : ℍ => (z : ℂ)) '' s := by
    apply Set.inter_eq_right.mpr
    rintro _ ⟨z,hz,rfl⟩
    change ENNReal.ofReal (1 / z.im^2) ≠ 0
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  rw [he]
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap s hs).measure_pos volume
    (hne.image _)

lemma seed_mass_pos {R : ℝ} (hR : 0 < R) (z : ℍ) :
    0 < ∫ w, smoothSeed R z w ∂halfPlaneArea := by
  apply (integral_pos_iff_support_of_nonneg (smoothSeed_nonneg R z)
    (smoothSeed_integrable hR z)).2
  apply halfPlaneArea_open_pos _ (smoothSeed_continuous R z).isOpen_support
  exact ⟨z, by simp [Function.mem_support, smoothSeed_self]⟩

/-- Normalize with actual hyperbolic area, without an assumed mass certificate. -/
def normalizedSeed (R : ℝ) (z w : ℍ) : ℝ :=
  smoothSeed R z w / (∫ v, smoothSeed R z v ∂halfPlaneArea)

lemma normalizedSeed_nonneg {R : ℝ} (hR : 0 < R) (z w : ℍ) :
    0 ≤ normalizedSeed R z w :=
  div_nonneg (smoothSeed_nonneg R z w) (seed_mass_pos hR z).le

lemma normalizedSeed_integrable {R : ℝ} (hR : 0 < R) (z : ℍ) :
    Integrable (normalizedSeed R z) halfPlaneArea :=
  (smoothSeed_integrable hR z).div_const _

lemma normalizedSeed_mass {R : ℝ} (hR : 0 < R) (z : ℍ) :
    (∫ w, normalizedSeed R z w ∂halfPlaneArea) = 1 := by
  simp only [normalizedSeed, integral_div]
  exact div_self (ne_of_gt (seed_mass_pos hR z))

lemma normalizedSeed_zero {R : ℝ} (hR : 0 < R) (z w : ℍ)
    (h : R ≤ pointPair z w) : normalizedSeed R z w = 0 := by
  simp [normalizedSeed, smoothSeed_zero hR z w h]

#print axioms seed_mass_pos
#print axioms normalizedSeed_mass
end Auxiliary.WeakSpectralSmoothing20261016
