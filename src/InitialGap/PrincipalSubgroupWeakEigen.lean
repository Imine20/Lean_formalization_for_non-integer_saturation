import InitialGap.PrincipalDeckAverageEnergy
import InitialGap.PrincipalActualRayleighMinimizer

/-! SOURCE-ONLY integration draft. Actual compact-head, joint-seven, averaging
and actual-minimizer parents require their independent acceptance before this
leaf is compiled. A finite subgroup is structural data, not a spectral certificate. -/
set_option maxHeartbeats 2000000

noncomputable section
namespace InitialGap.PrincipalSubgroupWeakEigen20261016
open AnalyticDensity20261016 PrincipalClosedGradient20261016
open PrincipalGradientHilbertForm20261016 PrincipalDeckHilbert20261016
open PrincipalDeckAverageEnergy20261016 PrincipalRayleighInfimum20261016
open PrincipalRayleighEulerLagrange20261016 PrincipalActualRayleighMinimizer20261016
open Auxiliary.FiniteHilbertAverage20261016 Auxiliary.FiniteAverageBilinear20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
local instance gammaNormal : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N
variable (S : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)) [Fintype S]

/-- The actual finite-subgroup average of the already proved original deck action. -/
def subgroupAverage : HilbertDomain N →L[ℝ] HilbertDomain N :=
  average ((quotientHilbertDeckRepresentation N).comp S.subtype)

theorem subgroupAverage_idempotent (x : HilbertDomain N) :
    subgroupAverage N S (subgroupAverage N S x) = subgroupAverage N S x :=
  average_idempotent _ x

theorem subgroupAverage_complement_kernel (x : HilbertDomain N) :
    subgroupAverage N S (x - subgroupAverage N S x) = 0 :=
  average_eq_zero_of_sub _ x

theorem subgroupAverage_energy (x y : HilbertDomain N) :
    energyBilinear N (subgroupAverage N S x) y =
      energyBilinear N x (subgroupAverage N S y) := by
  apply average_bilinear ((quotientHilbertDeckRepresentation N).comp S.subtype)
    (energyLinearForm N)
  intro g u v
  exact quotientDeck_energy N (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) u v

theorem subgroupAverage_scalar (x y : HilbertDomain N) :
    inner ℝ (scalarInclusion N (subgroupAverage N S x)) (scalarInclusion N y) =
      inner ℝ (scalarInclusion N x) (scalarInclusion N (subgroupAverage N S y)) := by
  apply average_bilinear ((quotientHilbertDeckRepresentation N).comp S.subtype)
    (scalarLinearForm N)
  intro g u v
  exact quotientDeck_scalar N (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) u v

/-- Orthogonality is derived from actual average zero and actual invariant forms. -/
theorem kernel_energy_orthogonal {x : HilbertDomain N}
    (hx : subgroupAverage N S x = 0) (v : HilbertDomain N) :
    inner ℝ (gradientProjection N x)
      (gradientProjection N (subgroupAverage N S v)) = 0 := by
  change energyBilinear N x (subgroupAverage N S v) = 0
  rw [← subgroupAverage_energy N S x v, hx]
  simp [energyBilinear]

theorem kernel_scalar_orthogonal {x : HilbertDomain N}
    (hx : subgroupAverage N S x = 0) (v : HilbertDomain N) :
    inner ℝ (scalarInclusion N x)
      (scalarInclusion N (subgroupAverage N S v)) = 0 := by
  rw [← subgroupAverage_scalar N S x v, hx, map_zero, inner_zero_left]

/-- The ACTUAL constrained minimum yields a GLOBAL weak equation by splitting
any test vector into its actual subgroup-average and its actual kernel complement. -/
theorem minimizer_global_weak_equation (x : HilbertDomain N)
    (hx : x ∈ unitConstraintSet N (subgroupAverage N S))
    (hmin : ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N (subgroupAverage N S))
    (v : HilbertDomain N) :
    inner ℝ (gradientProjection N x) (gradientProjection N v) =
      rayleighInfimum N (subgroupAverage N S) *
        inner ℝ (scalarInclusion N x) (scalarInclusion N v) := by
  have h := actual_minimizer_euler_lagrange N (subgroupAverage N S) x hx hmin
    (v - subgroupAverage N S v) (subgroupAverage_complement_kernel N S v)
  simp only [map_sub, inner_sub_right] at h
  rw [kernel_energy_orthogonal N S hx.1 v,
    kernel_scalar_orthogonal N S hx.1 v, sub_zero, sub_zero] at h
  exact h

/-- Some ACTUAL subgroup element moves a unit-mass average-zero vector.
No last-kernel displacement or primitive representation certificate is supplied. -/
theorem exists_subgroup_moves (x : HilbertDomain N)
    (hx : x ∈ unitConstraintSet N (subgroupAverage N S)) :
    ∃ g : S, quotientHilbertDeckRepresentation N (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) x ≠ x := by
  classical
  by_contra h
  push_neg at h
  have hf : subgroupAverage N S x = x :=
    average_fixed ((quotientHilbertDeckRepresentation N).comp S.subtype) x h
  have hz : x = 0 := hf.symm.trans hx.1
  have hm := hx.2
  simp [hz] at hm

/-- No compactness/minimizer/weak-equation premise: the genuine original quotient
compact-head theorem and the constructed minimizing sequence supply existence. -/
theorem exists_actual_subgroup_weak_minimizer
    (hne : (unitConstraintSet N (subgroupAverage N S)).Nonempty)
    (hlam : rayleighInfimum N (subgroupAverage N S) < 1 / 8) :
    ∃ x : HilbertDomain N,
      x ∈ unitConstraintSet N (subgroupAverage N S) ∧
      ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N (subgroupAverage N S) ∧
      (∀ v : HilbertDomain N,
        inner ℝ (gradientProjection N x) (gradientProjection N v) =
          rayleighInfimum N (subgroupAverage N S) *
            inner ℝ (scalarInclusion N x) (scalarInclusion N v)) ∧
      ∃ g : S, quotientHilbertDeckRepresentation N
        (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) x ≠ x := by
  obtain ⟨x, hx, he⟩ := exists_actual_minimizer N (subgroupAverage N S) hne hlam
  exact ⟨x, hx, he, minimizer_global_weak_equation N S x hx he,
    exists_subgroup_moves N S x hx⟩

end InitialGap.PrincipalSubgroupWeakEigen20261016
