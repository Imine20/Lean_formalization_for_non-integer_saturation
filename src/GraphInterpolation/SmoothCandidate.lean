import GraphInterpolation.SmoothPeriodization
import GraphInterpolation.CongruenceCandidate

namespace GraphInterpolation
open UpperHalfPlane InitialGap.AnalyticDensity20261016
open scoped MatrixGroups Manifold ContDiff
noncomputable section

/-- No boundedness assumption on graph coefficients is needed for local smoothness. -/
theorem smooth_graphNumerator (n : ℕ) (rho : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ rho) (hs : HasCompactSupport rho) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (graphNumerator n rho f) := by
  apply contMDiff_finsum
    (fun g => (hr.comp (smooth_integral_action g)).mul contMDiff_const)
  apply (locallyFinite_orbit_support rho hs).subset
  intro g z hz
  exact left_ne_zero_of_mul hz

/-- A cutoff of the normalized candidate; the energy of phi is not discarded. -/
def cutoffGraphLift (n : ℕ) (rho phi : ℍ → ℝ) (f : OriginalGroup n → ℝ) (z : ℍ) : ℝ :=
  phi z * graphLift n rho f z

/-- Global smoothness, including the zero-denominator region, follows from an ordinary
support-in-positive-locus condition. Constructing rho and phi satisfying it remains separate. -/
theorem smooth_cutoffGraphLift (n : ℕ) (rho phi : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ rho) (hs : HasCompactSupport rho)
    (hp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ phi)
    (hcover : ∀ z ∈ tsupport phi, periodize rho z ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (cutoffGraphLift n rho phi f) := by
  intro z
  by_cases hz : periodize rho z = 0
  · have hnot : z ∉ tsupport phi := fun h => hcover z h hz
    have he := notMem_tsupport_iff_eventuallyEq.mp hnot
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with w hw
    simp [cutoffGraphLift, hw]
  · exact (hp z).mul (((smooth_graphNumerator n rho f hr hs) z).div₀
      ((smooth_periodize rho hr hs) z) hz)

/-- Any actually invariant cutoff preserves original congruence automorphy. -/
theorem cutoffGraphLift_automorphic (n : ℕ) (rho phi : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z)
    (h : CongruenceSubgroup.Gamma (3^(n+1))) (z : ℍ) :
    cutoffGraphLift n rho phi f (h • z) = cutoffGraphLift n rho phi f z := by
  have hi : phi (h • z) = phi z := hp h.val z
  simp only [cutoffGraphLift, hi, graphLift_automorphic]

/-- The cutoff candidate descends to the same actual principal surface. -/
def cutoffGraphCandidate (n : ℕ) (rho phi : ℍ → ℝ) (f : OriginalGroup n → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z) :
    PrincipalSurface (3^(n+1)) → ℝ :=
  Quotient.lift (cutoffGraphLift n rho phi f) (by
    intro z w hzw
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hzw
    rw [← hh]
    exact cutoffGraphLift_automorphic n rho phi f hp h w)

@[simp] theorem cutoffGraphCandidate_projection (n : ℕ) (rho phi : ℍ → ℝ)
    (f : OriginalGroup n → ℝ)
    (hp : ∀ (g : IntegralGroup) (z : ℍ), phi (g • z) = phi z) (z : ℍ) :
    cutoffGraphCandidate n rho phi f hp (principalProjection (3^(n+1)) z) =
      cutoffGraphLift n rho phi f z := rfl

end
end GraphInterpolation
