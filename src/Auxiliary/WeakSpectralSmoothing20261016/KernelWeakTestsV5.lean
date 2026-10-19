import Auxiliary.WeakSpectralSmoothing20261016.SmoothRowsV6
import Auxiliary.WeakSpectralSmoothing20261016.GlobalL2V6
import InitialGap.PrincipalGradientHilbertForm

noncomputable section
open MeasureTheory UpperHalfPlane
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalClosedGradient20261016
open InitialGap.PrincipalGradientOperator20261016 InitialGap.PrincipalL2GradientDomain20261016
open InitialGap.PrincipalGradientHilbertForm20261016

/-- Derived compact smooth ACTUAL quotient row, a legitimate original core test. -/
def kernelRowCore (N : ℕ) {R : ℝ} (hR : 0 < R) (q : PrincipalSurface N) : compactSmoothSpace N :=
  ⟨kernelRow N R q, kernelRow_smoothScalar N hR q, kernelRow_hasCompactSupport N hR q⟩

def kernelRowTest (N : ℕ) [NeZero N] [Fact (3 ≤ N)] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) : HilbertDomain N :=
  coreHilbertLift N (scalarCoreEquiv N (kernelRowCore N hR q))

lemma kernelRowTest_scalar (N : ℕ) [NeZero N] [Fact (3 ≤ N)] {R : ℝ} (hR : 0 < R)
    (q : PrincipalSurface N) : scalarInclusion N (kernelRowTest N hR q) = kernelRowL2 N hR q := by
  change scalarOperator N (kernelRowCore N hR q) = kernelRowL2 N hR q
  apply Lp.ext
  exact (scalarOperator_ae N (kernelRowCore N hR q)).trans (kernelRow_memLp N hR q 2).coeFn_toLp.symm

/-- The GLOBAL original weak equation can actually be tested against the constructed rows.
Identifying this energy pairing with the classical output Laplacian remains necessary. -/
lemma weakEigen_kernel_test (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (x : HilbertDomain N) (lam : ℝ)
    (hweak : ∀ v : HilbertDomain N, energyBilinear N x v =
      lam * inner ℝ (scalarInclusion N x) (scalarInclusion N v))
    {R : ℝ} (hR : 0 < R) (q : PrincipalSurface N) :
    energyBilinear N x (kernelRowTest N hR q) =
      lam * pointwiseRegularizer N hR (scalarInclusion N x) q := by
  rw [hweak, kernelRowTest_scalar, real_inner_comm]
  rfl

#print axioms weakEigen_kernel_test
end Auxiliary.WeakSpectralSmoothing20261016
