import InitialGap.PrincipalRayleighInfimum
import InitialGap.PrincipalCompactWeak

/-! A genuine conditional actual-HG minimizer theorem. The sole analytic bridge
still required is compactness of the ACTUAL fixed-head CLM. No minimizer, deficit,
weak subsequence, strong original sequence, or nonescape certificate is an input.
Source draft: the independent compact-weak module and native gates remain pending. -/
noncomputable section
open Set Filter Topology
set_option maxHeartbeats 2000000
namespace InitialGap.PrincipalRayleighMinimizer20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalHilbertNonescape20261016 PrincipalRayleighInfimum20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016
open Auxiliary.RayleighFilterTransport20261016 Auxiliary.HilbertCompactWeak20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- BELOW the actual nonescape threshold, compactness of the actual fixed-head map
implies attainment of the real Rayleigh infimum in the genuine linear constraint.
The compactness premise is explicit and must later be discharged by the actual
quotient/chart/Rellich construction; this theorem is not an unconditional claim. -/
theorem exists_actual_low_rayleigh_minimizer
    (T : HilbertDomain N →L[ℝ] K) (Y : ℝ) (hY : 1 ≤ Y)
    (hne : (unitConstraintSet N T).Nonempty)
    (hcompact : IsCompactOperator ((coreRestriction N Y).comp (scalarInclusion N)))
    (hlam : rayleighInfimum N T < 1 / 8) :
    ∃ x : HilbertDomain N,
      x ∈ unitConstraintSet N T ∧ ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N T := by
  obtain ⟨u, hu, henergy, hbound⟩ := exists_minimizing_sequence N T hne
  obtain ⟨x, _hx, F, hFne, hFmap, hFnhds⟩ :=
    exists_weak_refining_filter (HilbertDomain N) atTop u 0 (rayleighInfimum N T + 3)
      (Filter.Eventually.of_forall hbound)
  letI : F.NeBot := hFne
  let v : WeakDual ℝ (HilbertDomain N) → HilbertDomain N :=
    rieszInverse (HilbertDomain N)
  have hweak := refining_riesz_weak_tendsto F x hFnhds
  have hmassSeq : Tendsto (fun n => ‖scalarInclusion N (u n)‖ ^ 2) atTop (𝓝 1) := by
    have heq : (fun n => ‖scalarInclusion N (u n)‖ ^ 2) = (fun _ : ℕ => (1 : ℝ)) := by
      funext n
      exact (hu n).2
    rw [heq]
    exact tendsto_const_nhds
  have hmassV := refining_riesz_tendsto atTop u F hFmap
    (fun w => ‖scalarInclusion N w‖ ^ 2) 1 hmassSeq
  have henergyV := refining_riesz_tendsto atTop u F hFmap
    (fun w => ‖gradientProjection N w‖ ^ 2) (rayleighInfimum N T) henergy
  have hconstraintV := refining_riesz_eventually atTop u F hFmap
    (fun w => T w = 0) (Filter.Eventually.of_forall (fun n => (hu n).1))
  have hboundV := refining_riesz_eventually atTop u F hFmap
    (fun w => w ∈ Metric.closedBall 0 (rayleighInfimum N T + 3))
    (Filter.Eventually.of_forall hbound)
  have hcore := compact_map_tendsto_of_weak
    ((coreRestriction N Y).comp (scalarInclusion N)) hcompact F v x
    (rayleighInfimum N T + 3) hboundV hweak
  have hretained := actual_infimum_retention N T Y hY F v x hlam hweak
    hmassV henergyV hconstraintV hcore
  exact ⟨x, hretained⟩

end InitialGap.PrincipalRayleighMinimizer20261016
