import Auxiliary.LowEigenspace20261016.ActualEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option maxHeartbeats 2000000
noncomputable section
namespace InitialGap.PrincipalWeakL2OrthonormalFamily20261016
open Auxiliary.LowEigenspace20261016
open InitialGap.PrincipalGradientHilbertForm20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

/-- The original graph inner product and scalar L2 inner product on the
actual global weak eigenspace. No new inner product is installed. -/
theorem weak_inner_eq (lam : ℝ) (u v : weakEigenspace N lam) :
    inner ℝ u v = (1 + lam) *
      inner ℝ (scalarInclusion N u) (scalarInclusion N v) := by
  change inner ℝ (u : HilbertDomain N) (v : HilbertDomain N) = _
  rw [inner_eq_scalar_add_energy N, u.property v]
  ring

/-- An actual rank-indexed family of original HG weak eigenvectors whose
scalar inclusions, rather than their graph-norm vectors, are orthonormal.
The sqrt(1+lam) factor is essential, including at the lambda-zero endpoint. -/
theorem exists_scalar_orthonormal_weak_family (lam : ℝ)
    (hlam : 0 ≤ lam) (hlt : lam < 1 / 8) :
    ∃ f : Fin (Module.finrank ℝ (weakEigenspace N lam)) → HilbertDomain N,
      Orthonormal ℝ (fun i => scalarInclusion N (f i)) ∧
      (∀ i, f i ∈ weakEigenspace N lam) ∧
      (∀ i, energyBilinear N (f i) (f i) = lam) ∧
      (∀ i, ‖scalarInclusion N (f i)‖ = 1) := by
  letI : FiniteDimensional ℝ (weakEigenspace N lam) :=
    actual_weakEigenspace_finiteDimensional N lam hlam hlt
  let b := stdOrthonormalBasis ℝ (weakEigenspace N lam)
  let c : ℝ := Real.sqrt (1 + lam)
  have hpos : 0 < 1 + lam := by linarith
  have hc : c * c = 1 + lam := by
    dsimp [c]
    nlinarith [Real.sq_sqrt hpos.le]
  let f : Fin (Module.finrank ℝ (weakEigenspace N lam)) → HilbertDomain N :=
    fun i => ((c • b i : weakEigenspace N lam) : HilbertDomain N)
  have hv : Orthonormal ℝ (fun i => scalarInclusion N (f i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hbase := (orthonormal_iff_ite.mp b.orthonormal) i j
    have hb : inner ℝ (c • b i : weakEigenspace N lam) (c • b j : weakEigenspace N lam) =
        (1 + lam) * (if i = j then (1 : ℝ) else 0) := by
      calc
        _ = c * (c * inner ℝ (b i) (b j)) :=
          (real_inner_smul_left (b i) (c • b j) c).trans
            (congrArg (c * ·) (real_inner_smul_right (b i) (b j) c))
        _ = _ := by rw [hbase, ← mul_assoc, hc]
    have hw := weak_inner_eq N lam (c • b i) (c • b j)
    change inner ℝ (c • b i : weakEigenspace N lam) (c • b j : weakEigenspace N lam) = (1 + lam) *
      inner ℝ (scalarInclusion N (f i)) (scalarInclusion N (f j)) at hw
    exact (mul_left_cancel₀ (ne_of_gt hpos)) (hw.symm.trans hb)
  refine ⟨f, hv, ?_, ?_, fun i => hv.norm_eq_one i⟩
  · intro i
    exact (c • b i).property
  · intro i
    calc
      energyBilinear N (f i) (f i) = lam * ‖scalarInclusion N (f i)‖ ^ 2 := by
        have h := (c • b i).property (f i)
        change energyBilinear N (f i) (f i) =
          lam * inner ℝ (scalarInclusion N (f i)) (scalarInclusion N (f i)) at h
        simpa only [real_inner_self_eq_norm_sq] using h
      _ = lam := by rw [hv.norm_eq_one i]; ring

#print axioms weak_inner_eq
#print axioms exists_scalar_orthonormal_weak_family
end InitialGap.PrincipalWeakL2OrthonormalFamily20261016
