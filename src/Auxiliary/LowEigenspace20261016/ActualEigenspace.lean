import Auxiliary.QuotientCompact20261016.ActualCompactHead
import InitialGap.PrincipalCompactWeak

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
open Topology
namespace Auxiliary.LowEigenspace20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalHilbertNonescape20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

/-- Global weak eigenvectors in the unchanged original WithLp 2 form domain. -/
def weakEigenspace (lam : ℝ) : Submodule ℝ (HilbertDomain N) where
  carrier := {u | ∀ v : HilbertDomain N,
    energyBilinear N u v = lam * inner ℝ (scalarInclusion N u) (scalarInclusion N v)}
  zero_mem' := by simp
  add_mem' := by
    intro u w hu hw v
    simp only [map_add, LinearMap.add_apply, inner_add_left, hu v, hw v, mul_add]
  smul_mem' := by
    intro c u hu v
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left,
      hu v]
    ring

@[simp] theorem mem_weakEigenspace (lam : ℝ) (u : HilbertDomain N) :
    u ∈ weakEigenspace N lam ↔ ∀ v : HilbertDomain N,
    energyBilinear N u v = lam * inner ℝ (scalarInclusion N u) (scalarInclusion N v) := Iff.rfl

/-- Closedness follows from the actual continuous energy and scalar pairings. -/
theorem weakEigenspace_isClosed (lam : ℝ) : IsClosed (weakEigenspace N lam : Set (HilbertDomain N)) := by
  change IsClosed {u : HilbertDomain N | ∀ v : HilbertDomain N, _}
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro v
  have he : Continuous (fun u : HilbertDomain N => energyBilinear N u v) := by
    change Continuous (fun u : HilbertDomain N =>
      inner ℝ (gradientProjection N u) (gradientProjection N v))
    exact (gradientProjection N).continuous.inner continuous_const
  have hs : Continuous (fun u : HilbertDomain N =>
      lam * inner ℝ (scalarInclusion N u) (scalarInclusion N v)) :=
    continuous_const.mul ((scalarInclusion N).continuous.inner continuous_const)
  exact isClosed_eq he hs

instance weakEigenspace_complete (lam : ℝ) : CompleteSpace (weakEigenspace N lam) :=
  (weakEigenspace_isClosed N lam).completeSpace_coe

def compactHead : HilbertDomain N →L[ℝ] InitialGap.PrincipalClosedGradient20261016.ScalarL2 N :=
  (coreRestriction N 1).comp (scalarInclusion N)

theorem compactHead_compact : IsCompactOperator (compactHead N) :=
  Auxiliary.QuotientCompact20261016.actual_original_compact_head N 1

theorem weak_energy_self (lam : ℝ) (u : weakEigenspace N lam) :
    ‖gradientProjection N u‖^2 = lam * ‖scalarInclusion N u‖^2 := by
  have h := u.property (u : HilbertDomain N)
  change inner ℝ (gradientProjection N u) (gradientProjection N u) = _ at h
  simpa only [real_inner_self_eq_norm_sq] using h

theorem weak_norm_sq (lam : ℝ) (u : weakEigenspace N lam) :
    ‖u‖^2 = (1+lam) * ‖scalarInclusion N u‖^2 := by
  have h := inner_eq_scalar_add_energy N (u : HilbertDomain N) u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, u.property u] at h
  rw [real_inner_self_eq_norm_sq] at h
  change ‖(u : HilbertDomain N)‖^2 = _
  nlinarith

def eigenBound (lam : ℝ) : NNReal :=
  ⟨Real.sqrt ((1+32*CuspHardy.cutoffC^2)*(1+lam)/(1-8*lam)), Real.sqrt_nonneg _⟩

/-- The genuine lower bound is derived from original nonescape, tested at u itself. -/
theorem weak_norm_bound (lam : ℝ) (hlam : 0 ≤ lam) (hlt : lam < 1/8)
    (u : weakEigenspace N lam) :
    ‖u‖ ≤ eigenBound lam * ‖compactHead N u‖ := by
  have hd : 0 < 1-8*lam := by linarith
  have ha : 0 ≤ 1+32*CuspHardy.cutoffC^2 := by positivity
  have hl : 0 ≤ 1+lam := by linarith
  have h := actual_hilbert_nonescape N 1 le_rfl (u : HilbertDomain N)
  rw [weak_energy_self N lam u] at h
  have hm : (1-8*lam)*‖scalarInclusion N u‖^2 ≤
      (1+32*CuspHardy.cutoffC^2)*‖compactHead N u‖^2 := by
    change ‖scalarInclusion N u‖^2 ≤
      (1+32*CuspHardy.cutoffC^2)*‖compactHead N u‖^2 +
      8*(lam*‖scalarInclusion N u‖^2) at h
    nlinarith
  have hm' := mul_le_mul_of_nonneg_left hm hl
  have hn := weak_norm_sq N lam u
  have hs : ‖u‖^2 ≤
      ((1+32*CuspHardy.cutoffC^2)*(1+lam)/(1-8*lam))*‖compactHead N u‖^2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    nlinarith
  have hc : 0 ≤ (1+32*CuspHardy.cutoffC^2)*(1+lam)/(1-8*lam) :=
    div_nonneg (mul_nonneg ha hl) hd.le
  apply (sq_le_sq₀ (norm_nonneg u) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖u‖^2 ≤ (Real.sqrt _ * ‖compactHead N u‖)^2
  rw [mul_pow, Real.sq_sqrt hc]
  exact hs

/-- Finite dimension of this actual low weak eigenspace, with no compactness premise. -/
theorem actual_weakEigenspace_finiteDimensional (lam : ℝ) (hlam : 0 ≤ lam) (hlt : lam < 1/8) :
    FiniteDimensional ℝ (weakEigenspace N lam) :=
  Auxiliary.CompactBoundedBelow20261016.finiteDimensional_submodule_of_compact_bound
    (compactHead N) (compactHead_compact N)
    (weakEigenspace N lam) (weakEigenspace_isClosed N lam)
    (eigenBound lam) (weak_norm_bound N lam hlam hlt)

end Auxiliary.LowEigenspace20261016
