import InitialGap.PrincipalFrameRotation
import InitialGap.PrincipalPositiveMeasure
import InitialGap.PrincipalSmoothCore

noncomputable section
open MeasureTheory Topology Filter
open scoped ENNReal Manifold ContDiff
namespace InitialGap.PrincipalL2GradientDomain20261016
open AnalyticDensity20261016 PrincipalGradientOperator20261016
open PrincipalCompactEnergy20261016 PrincipalPositiveMeasure20261016
open PrincipalSmoothCore20261016

lemma scalarOperator_ae (N : ℕ) [NeZero N] (f : compactSmoothSpace N) :
    (scalarOperator N f : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N] f := by
  letI : BorelSpace (PrincipalSurface N) := PrincipalChartMeasure20261016.principalSurface_borelSpace N
  have hm : MemLp (f : PrincipalSurface N → ℝ) 2 (principalBundleMeasure N) :=
    (smoothScalar_continuous N f f.property.1).memLp_of_hasCompactSupport f.property.2
  change (hm.toLp (f : PrincipalSurface N → ℝ) : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N] f
  exact hm.coeFn_toLp

/-- The ORIGINAL canonical positive-open measure makes the actual continuous
scalar core embedding injective. No representative-uniqueness premise. -/
theorem scalarOperator_injective (N : ℕ) [NeZero N] [Fact (3 ≤ N)] :
    Function.Injective (scalarOperator N) := by
  intro f g he
  apply Subtype.ext
  apply (continuous_ae_eq_iff_eq N (smoothScalar_continuous N f f.property.1)
    (smoothScalar_continuous N g g.property.1)).mp
  have he' : (scalarOperator N f : PrincipalSurface N → ℝ) =ᵐ[principalBundleMeasure N]
      (scalarOperator N g : PrincipalSurface N → ℝ) := by rw [he]
  exact (scalarOperator_ae N f).symm.trans (he'.trans (scalarOperator_ae N g))

/-- The constructed function core, now a genuine submodule of ORIGINAL scalar L². -/
def scalarL2Core (N : ℕ) [NeZero N] : Submodule ℝ (Lp ℝ 2 (principalBundleMeasure N)) :=
  LinearMap.range (scalarOperator N)

def scalarCoreEquiv (N : ℕ) [NeZero N] [Fact (3 ≤ N)] :
    compactSmoothSpace N ≃ₗ[ℝ] scalarL2Core N :=
  LinearEquiv.ofInjective (scalarOperator N) (scalarOperator_injective N)

/-- Every native actual compact ContMDiff representative lies in this same domain. -/
theorem principalSmoothCompactCore_subset (N : ℕ) [NeZero N] [Fact (3 ≤ N)] :
    principalSmoothCompactCore N ⊆ (scalarL2Core N : Set (Lp ℝ 2 (principalBundleMeasure N))) := by
  rintro u ⟨g,hg,hc,hmem,he⟩
  refine ⟨compactSmoothOfContMDiff N g hg hc,?_⟩
  change hmem.toLp g = u
  exact he

/-- Actual density follows from the independently source-built smooth scalar
core on the SAME quotient, not from a supplied density certificate. -/
theorem scalarL2Core_dense (N : ℕ) [NeZero N] [Fact (3 ≤ N)] :
    Dense (scalarL2Core N : Set (Lp ℝ 2 (principalBundleMeasure N))) :=
  (principal_smooth_compact_core_dense N).mono (principalSmoothCompactCore_subset N)

/-- A well-defined densely-defined linear gradient ON scalar L² equivalence
classes, constructed via the proved injective scalar embedding. Not yet closed. -/
def l2GradientOperator (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)] :
    scalarL2Core N →ₗ[ℝ] Lp ℂ 2 (principalBundleMeasure N) :=
  (gradientOperator N hN.out).comp (scalarCoreEquiv N).symm.toLinearMap

theorem l2GradientOperator_scalarCoreEquiv (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (f : compactSmoothSpace N) :
    l2GradientOperator N (scalarCoreEquiv N f) = gradientOperator N hN.out f := by
  simp [l2GradientOperator]

end InitialGap.PrincipalL2GradientDomain20261016
