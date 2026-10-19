import InitialGap.PrincipalSubgroupWeakEigen

/-! SOURCE-ONLY actual-congruence integration. This derives movement inside the
original previous principal subgroup, without a finite-label displacement premise.
The predecessor Q6, joint-seven and actual-minimizer drafts still require their
independent acceptance; this leaf has not been compiled or accepted. -/
set_option maxHeartbeats 2000000

noncomputable section
namespace InitialGap.PrincipalCongruenceWeakEigen20261016
open AnalyticDensity20261016 PrincipalClosedGradient20261016
open PrincipalGradientHilbertForm20261016 PrincipalDeckHilbert20261016
open PrincipalRayleighInfimum20261016 PrincipalSubgroupWeakEigen20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
local instance gammaNormal : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- The actual image of Gamma(M) in the same original Gamma(N) quotient. -/
def congruenceImage (M : ℕ) : Subgroup (IntegralGroup ⧸ CongruenceSubgroup.Gamma N) :=
  (CongruenceSubgroup.Gamma M).map (QuotientGroup.mk' (CongruenceSubgroup.Gamma N))

noncomputable instance congruenceImageFintype (M : ℕ) : Fintype (congruenceImage N M) :=
  Fintype.ofFinite _

/-- Averaging uses all actual elements of that finite image subgroup. -/
def congruenceAverage (M : ℕ) : HilbertDomain N →L[ℝ] HilbertDomain N :=
  subgroupAverage N (congruenceImage N M)

/-- An actual unit vector in the genuine average kernel is moved by an actual
integral matrix in Gamma(M). No movement or conductor certificate is assumed. -/
theorem exists_integral_congruence_moves (M : ℕ) (x : HilbertDomain N)
    (hx : x ∈ unitConstraintSet N (congruenceAverage N M)) :
    ∃ A : IntegralGroup, A ∈ CongruenceSubgroup.Gamma M ∧
      hilbertDeckIsometry N A x ≠ x := by
  obtain ⟨g, hg⟩ := exists_subgroup_moves N (congruenceImage N M) x hx
  obtain ⟨A, hA, hquotient⟩ := g.property
  have he : (QuotientGroup.mk A : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) =
      (g : IntegralGroup ⧸ CongruenceSubgroup.Gamma N) := hquotient
  have hm : quotientHilbertDeckRepresentation N (QuotientGroup.mk A) x ≠ x := by
    rwa [he]
  refine ⟨A, hA, ?_⟩
  simpa only [quotientHilbertDeckRepresentation_mk, hilbertDeckEquiv_apply] using hm

/-- The actual original compact-head/minimizing-sequence construction supplies
an all-test weak minimizer and detects an integral Gamma(M) element on it.
For the conductor tower instantiate N=3^n and M=3^(n-1). -/
theorem exists_actual_congruence_weak_minimizer (M : ℕ)
    (hne : (unitConstraintSet N (congruenceAverage N M)).Nonempty)
    (hlam : rayleighInfimum N (congruenceAverage N M) < 1 / 8) :
    ∃ x : HilbertDomain N,
      x ∈ unitConstraintSet N (congruenceAverage N M) ∧
      ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N (congruenceAverage N M) ∧
      (∀ v : HilbertDomain N,
        inner ℝ (gradientProjection N x) (gradientProjection N v) =
          rayleighInfimum N (congruenceAverage N M) *
            inner ℝ (scalarInclusion N x) (scalarInclusion N v)) ∧
      ∃ A : IntegralGroup, A ∈ CongruenceSubgroup.Gamma M ∧
        hilbertDeckIsometry N A x ≠ x := by
  obtain ⟨x, hx, he, hweak, _⟩ :=
    exists_actual_subgroup_weak_minimizer N (congruenceImage N M) hne hlam
  exact ⟨x, hx, he, hweak, exists_integral_congruence_moves N M x hx⟩

end InitialGap.PrincipalCongruenceWeakEigen20261016
