import InitialGap.OrbitCount
import Mathlib.Topology.LocallyFinite

/-! Actual integral transporters. No congruence level or spectral premise occurs. -/
namespace GraphInterpolation
open UpperHalfPlane
open InitialGap.RadialRows20261016 InitialGap.PositiveKernel20261016
open InitialGap.AnalyticDensity20261016
open scoped MatrixGroups
noncomputable section

/-- All matrices carrying a point of K into L. The ineffective center is retained. -/
def transporters (K L : Set ℍ) : Set IntegralGroup :=
  {g | ∃ z ∈ K, g • z ∈ L}

/-- Compact supports give one fixed finite alphabet, before choosing any level. -/
theorem transporters_finite (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L) :
    (transporters K L).Finite := by
  obtain ⟨A, hA⟩ := hK.bddAbove_image ((continuous_const : Continuous (fun _ : ℍ => I)).dist continuous_id).continuousOn
  obtain ⟨B, hB⟩ := hL.bddAbove_image ((continuous_const : Continuous (fun _ : ℍ => I)).dist continuous_id).continuousOn
  apply (integral_displacement_finite (A+B)).subset
  rintro g ⟨z, hz, hgz⟩
  have ha : dist I z ≤ A := hA (Set.mem_image_of_mem _ hz)
  have hb : dist I (g • z) ≤ B := hB (Set.mem_image_of_mem _ hgz)
  have hi := InitialGap.PositiveKernel20261016.integral_dist_invariant g z I
  calc
    dist I (g • I) ≤ dist I (g • z) + dist (g • z) (g • I) := dist_triangle _ _ _
    _ = dist I (g • z) + dist I z := by rw [hi, dist_comm z I]
    _ ≤ A+B := by linarith

/-- Actual inverse translates of a compact support form a locally finite family. -/
theorem locallyFinite_preimages (K : Set ℍ) (hK : IsCompact K) :
    LocallyFinite (fun g : IntegralGroup => (fun z : ℍ => g • z) ⁻¹' K) := by
  intro z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z (by norm_num), ?_⟩
  apply (transporters_finite (Metric.closedBall z 1) K (isCompact_closedBall z 1) hK).subset
  intro g hg
  obtain ⟨w, hwK, hwball⟩ := hg
  exact ⟨w, Metric.ball_subset_closedBall hwball, hwK⟩

/-- Pointwise sums over compact supports have genuinely finite support. -/
theorem finite_orbit_support (rho : ℍ → ℝ) (h : HasCompactSupport rho) (z : ℍ) :
    (Function.support (fun g : IntegralGroup => rho (g • z))).Finite := by
  apply (transporters_finite {z} (tsupport rho) (isCompact_singleton) h).subset
  intro g hg
  exact ⟨z, rfl, subset_closure hg⟩

end
end GraphInterpolation
