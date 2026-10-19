import GraphInterpolation.CompactTransporters
import Mathlib.Topology.Algebra.Monoid

namespace GraphInterpolation
open UpperHalfPlane InitialGap.AnalyticDensity20261016 InitialGap.PositiveKernel20261016
open scoped MatrixGroups
noncomputable section

/-- Sum over the full actual integral group, including the ineffective center. -/
def periodize (rho : ℍ → ℝ) (z : ℍ) : ℝ := ∑ᶠ g : IntegralGroup, rho (g • z)

/-- Reindexing is by actual integral multiplication, with no quotient choice. -/
theorem periodize_invariant (rho : ℍ → ℝ) (g : IntegralGroup) (z : ℍ) :
    periodize rho (g • z) = periodize rho z := by
  simp only [periodize, ← mul_smul]
  exact finsum_comp_equiv (f := fun k : IntegralGroup => rho (k • z)) (Equiv.mulRight g)

theorem locallyFinite_orbit_support (rho : ℍ → ℝ) (h : HasCompactSupport rho) :
    LocallyFinite (fun g : IntegralGroup => Function.support (fun z : ℍ => rho (g • z))) := by
  apply (locallyFinite_preimages (tsupport rho) h).subset
  intro g z hz
  exact subset_closure hz

theorem continuous_periodize (rho : ℍ → ℝ) (hc : Continuous rho)
    (hs : HasCompactSupport rho) : Continuous (periodize rho) := by
  apply continuous_finsum _ (locallyFinite_orbit_support rho hs)
  intro g
  exact hc.comp (Isometry.of_dist_eq (integral_dist_invariant g)).continuous

theorem periodize_nonneg (rho : ℍ → ℝ) (hr : ∀ z, 0 ≤ rho z) (z : ℍ) :
    0 ≤ periodize rho z := finsum_nonneg (fun g => hr (g • z))

/-- Positivity is proved on the actual orbit saturation of the positive seed. -/
theorem periodize_pos (rho : ℍ → ℝ) (hs : HasCompactSupport rho)
    (hr : ∀ z, 0 ≤ rho z) (z : ℍ) (hz : ∃ g : IntegralGroup, 0 < rho (g • z)) :
    0 < periodize rho z :=
  finsum_pos' (fun g => hr (g • z)) hz (finite_orbit_support rho hs z)

/-- Normalized summands, defined everywhere; division by zero uses the field convention. -/
def weight (rho : ℍ → ℝ) (g : IntegralGroup) (z : ℍ) : ℝ :=
  rho (g • z) / periodize rho z

theorem weight_equivariant (rho : ℍ → ℝ) (g h : IntegralGroup) (z : ℍ) :
    weight rho g (h • z) = weight rho (g*h) z := by
  simp only [weight, periodize_invariant, mul_smul]

/-- Exact partition identity on the proved positive locus. -/
theorem sum_weight (rho : ℍ → ℝ) (z : ℍ) (hz : periodize rho z ≠ 0) :
    (∑ᶠ g : IntegralGroup, weight rho g z) = 1 := by
  simp only [weight, div_eq_mul_inv]
  rw [← finsum_mul]
  exact mul_inv_cancel₀ hz

/-- Constant data reproduce a base cutoff; the cutoff's gradient cost remains. -/
theorem constant_reproduction (rho phi : ℍ → ℝ) (a : ℝ) (z : ℍ)
    (hz : periodize rho z ≠ 0) :
    (∑ᶠ g : IntegralGroup, phi z * weight rho g z * a) = phi z * a := by
  simp_rw [mul_assoc]
  rw [← mul_finsum, ← finsum_mul, sum_weight rho z hz, one_mul]

end
end GraphInterpolation
