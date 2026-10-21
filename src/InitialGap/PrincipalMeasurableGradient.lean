import InitialGap.PrincipalSmoothEnergyBridge
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
attribute [local instance] Classical.propDecidable
open UpperHalfPlane Topology Filter MeasureTheory
open scoped ENNReal ContDiff
namespace InitialGap.PrincipalMeasurableGradient20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016 PrincipalChartMeasure20261016
open PrincipalHyperbolicDifferential20261016 PrincipalInvariantEnergy20261016
open PrincipalCompactEnergy20261016

/-- A countable cover by the actual derived quotient charts. -/
theorem exists_chart_cover (N : ℕ) (hN : 3 ≤ N) :
    ∃ c : ℕ → PrincipalSurface N, ∀ q, ∃ n, q ∈ (principalChart N hN (c n)).source := by
  obtain ⟨c,hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun q : PrincipalSurface N => (principalChart N hN q).source)
    (fun q => (principalChart N hN q).open_source) (by
      intro q _
      exact Set.mem_iUnion.mpr ⟨q,mem_principalChart_source N hN q⟩)
  exact ⟨c,fun q => Set.mem_iUnion.mp (hc (Set.mem_univ q))⟩

def chartCenters (N : ℕ) (hN : 3 ≤ N) : ℕ → PrincipalSurface N :=
  Classical.choose (exists_chart_cover N hN)

lemma chartCenters_cover (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    ∃ n, q ∈ (principalChart N hN (chartCenters N hN n)).source :=
  Classical.choose_spec (exists_chart_cover N hN) q

/-- Least chart index, giving a derived measurable partition. -/
def chartIndex (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) : ℕ :=
  @Nat.find (fun n => q ∈ (principalChart N hN (chartCenters N hN n)).source)
    (Classical.decPred _) (chartCenters_cover N hN q)

lemma chartIndex_mem (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    q ∈ (principalChart N hN (chartCenters N hN (chartIndex N hN q))).source :=
  Nat.find_spec (chartCenters_cover N hN q)

theorem chartIndex_measurable (N : ℕ) (hN : 3 ≤ N) : Measurable (chartIndex N hN) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  exact measurable_find (chartCenters_cover N hN)
    (fun n => (principalChart N hN (chartCenters N hN n)).open_source.measurableSet)

/-- Each local inverse section extended by a fixed harmless value off its source. -/
def chartLift (N : ℕ) (hN : 3 ≤ N) (n : ℕ) (q : PrincipalSurface N) : ℍ :=
  if q ∈ (principalChart N hN (chartCenters N hN n)).source then
    principalChart N hN (chartCenters N hN n) q else Classical.choice inferInstance

theorem chartLift_measurable (N : ℕ) (hN : 3 ≤ N) (n : ℕ) :
    Measurable (chartLift N hN n) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  exact (principalChart_measurable_restrict N hN (chartCenters N hN n)).dite
    measurable_const (principalChart N hN (chartCenters N hN n)).open_source.measurableSet

/-- A derived measurable lift of EVERY point of the original orbit quotient. -/
def selectedLift (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) : ℍ :=
  chartLift N hN (chartIndex N hN q) q

theorem selectedLift_measurable (N : ℕ) (hN : 3 ≤ N) : Measurable (selectedLift N hN) := by
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  letI : (n : ℕ) → DecidablePred (principalChart N hN (chartCenters N hN n)).source :=
    fun _ => Classical.decPred _
  exact Measurable.find (chartLift_measurable N hN)
    (fun n => (principalChart N hN (chartCenters N hN n)).open_source.measurableSet)
    (chartCenters_cover N hN)

theorem selectedLift_projection (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N) :
    principalProjection N (selectedLift N hN q) = q := by
  unfold selectedLift chartLift
  rw [if_pos (chartIndex_mem N hN q), ← principalChart_inverse N hN]
  exact (principalChart N hN _).left_inv (chartIndex_mem N hN q)

/-- Orthonormal-frame components of the genuine hyperbolic gradient in a lift. -/
def orthonormalGradient (N : ℕ) (f : PrincipalSurface N → ℝ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * gradientCoordinates (fderiv ℝ (scalarLift N f) (z : ℂ))

theorem orthonormalGradient_continuous (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Continuous (orthonormalGradient N f) := by
  have hd : Continuous (fun z : ℍ => fderiv ℝ (scalarLift N f) (z : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((hf z).fderiv_right (m := 0) (by simp)).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have hg : Continuous (fun z : ℍ => gradientCoordinates (fderiv ℝ (scalarLift N f) (z : ℂ))) := by
    unfold gradientCoordinates
    exact (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).add
      ((Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).mul continuous_const)
  exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul hg

/-- Actual measurable-frame realization; no frame certificate is supplied. -/
def frameGradient (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ) : PrincipalSurface N → ℂ :=
  orthonormalGradient N f ∘ selectedLift N hN

theorem frameGradient_measurable (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) : Measurable (frameGradient N hN f) :=
  (orthonormalGradient_continuous N f hf).measurable.comp (selectedLift_measurable N hN)

/-- Exact equality of the frame norm with genuine descended geometric energy. -/
theorem frameGradient_normSq (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (q : PrincipalSurface N) :
    Complex.normSq (frameGradient N hN f q) = energyDensity N f hf q := by
  have he := energyDensity_projection N f hf (selectedLift N hN q)
  rw [selectedLift_projection] at he
  rw [he]
  change Complex.normSq (((selectedLift N hN q).im : ℂ) *
    gradientCoordinates (fderiv ℝ (scalarLift N f) (selectedLift N hN q : ℂ))) =
    (selectedLift N hN q).im ^ 2 *
      Complex.normSq (gradientCoordinates (fderiv ℝ (scalarLift N f) (selectedLift N hN q : ℂ)))
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

end InitialGap.PrincipalMeasurableGradient20261016

namespace InitialGap.PrincipalMeasurableGradient20261016
open AnalyticDensity20261016 PrincipalHyperbolicDifferential20261016
open PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016

lemma frameGradient_norm (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (q : PrincipalSurface N) :
    ‖frameGradient N hN f q‖ = gradientLength N f hf q := by
  unfold gradientLength
  rw [← frameGradient_normSq N hN f hf q, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The constructed VECTOR gradient belongs to canonical L² on the actual compact smooth core. -/
theorem frameGradient_memLp (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    MemLp (frameGradient N hN f) 2 (principalBundleMeasure N) := by
  apply (compact_gradientLength_memLp N f hf hc).congr_norm
    (frameGradient_measurable N hN f hf).aestronglyMeasurable
  apply ae_of_all
  intro q
  rw [Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ gradientLength N f hf.differentiable q from Real.sqrt_nonneg _)]
  exact (frameGradient_norm N hN f hf.differentiable q).symm

/-- Actual L² vector, realized in the derived measurable orthonormal frame. -/
def gradientL2 (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    Lp ℂ 2 (principalBundleMeasure N) :=
  (frameGradient_memLp N hN f hf hc).toLp (frameGradient N hN f)

lemma gradientL2_ae (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (f : PrincipalSurface N → ℝ) (hf : SmoothScalar N f) (hc : HasCompactSupport f) :
    (gradientL2 N hN f hf hc : PrincipalSurface N → ℂ) =ᵐ[principalBundleMeasure N]
      frameGradient N hN f := MemLp.coeFn_toLp _

/-- Pointwise additivity follows from the actual scalar differential. -/
theorem frameGradient_add (N : ℕ) (hN : 3 ≤ N) (f g : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (hg : DifferentiableScalar N g) :
    frameGradient N hN (f+g) = frameGradient N hN f + frameGradient N hN g := by
  funext q
  have he : scalarLift N (f+g) = scalarLift N f + scalarLift N g := rfl
  unfold frameGradient orthonormalGradient
  simp only [Function.comp_apply, he, fderiv_add (hf _) (hg _)]
  simp [gradientCoordinates, mul_add, add_mul]
  ring

/-- Pointwise real homogeneity of the actual gradient. -/
theorem frameGradient_smul (N : ℕ) (hN : 3 ≤ N) (f : PrincipalSurface N → ℝ)
    (hf : DifferentiableScalar N f) (c : ℝ) :
    frameGradient N hN (c • f) = c • frameGradient N hN f := by
  funext q
  have he : scalarLift N (c • f) = c • scalarLift N f := rfl
  unfold frameGradient orthonormalGradient
  simp only [Function.comp_apply, he, fderiv_const_smul (hf _) c]
  simp [gradientCoordinates, Complex.real_smul, mul_add, add_mul]
  ring

end InitialGap.PrincipalMeasurableGradient20261016
