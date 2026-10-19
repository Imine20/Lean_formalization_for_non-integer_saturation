import GraphInterpolation.ConcreteBumpCoreV1
import GraphInterpolation.SmoothCandidate

/-!
# An actual invariant cutoff with a proved positive denominator

SOURCE_ONLY_NOT_COMPILED. Every function below is defined from the actual
three-bump seed and the full integral SL2 periodization. This proves structural
cutoff geometry and global smoothness, not a quantitative Dirichlet bound.
In particular, no O(1/Y) cutoff-energy estimate is asserted. The horizontal
periodized bump can vary in the cusp, so this cutoff is not supplied as a
small-energy witness. No fundamental-domain coverage certificate, positive
periodization certificate, graph-growth premise, or spectral premise is used.
-/

namespace GraphInterpolation.ConcreteCutoffGeometryV1

open Set UpperHalfPlane InitialGap.AnalyticDensity20261016
open GraphInterpolation.ConcreteBumpSeedV1 GraphInterpolation.ConcreteBumpCoreV1
open GraphInterpolation.ConcreteRectangleV2
open scoped MatrixGroups Manifold ContDiff

noncomputable section

/-- This scalar bump is one near zero and zero at every input at least one half. -/
def off : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The denominator is the original full-group periodization, with both central matrices. -/
def pY (Y : ℝ) : ℍ → ℝ := periodize (rhoY Y)

/-- An explicit cutoff; no desired support or regularity property is a field of this definition. -/
def phiY (Y : ℝ) (z : ℍ) : ℝ := 1 - off (pY Y z)

theorem pY_nonneg (Y : ℝ) (z : ℍ) : 0 ≤ pY Y z :=
  periodize_nonneg (rhoY Y) (fun w => (rhoY_mem_Icc Y w).1) z

/-- The actual identity summand is bounded by the genuinely finite full-group sum. -/
theorem rhoY_le_pY (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ) : rhoY Y z ≤ pY Y z := by
  change rhoY Y z ≤ ∑ᶠ g : IntegralGroup, rhoY Y (g • z)
  simpa only [one_smul] using
    (single_le_finsum (1 : IntegralGroup)
      (finite_orbit_support (rhoY Y) (rhoY_hasCompactSupport Y hY) z)
      (fun g => (rhoY_mem_Icc Y (g • z)).1))

theorem pY_contMDiff (Y : ℝ) (hY : 4 ≤ Y) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (pY Y) :=
  smooth_periodize (rhoY Y) (rhoY_contMDiff Y) (rhoY_hasCompactSupport Y hY)

theorem pY_invariant (Y : ℝ) (g : IntegralGroup) (z : ℍ) :
    pY Y (g • z) = pY Y z :=
  periodize_invariant (rhoY Y) g z

theorem phiY_mem_Icc (Y : ℝ) (z : ℍ) : phiY Y z ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ off (pY Y z) := off.nonneg
  have h1 : off (pY Y z) ≤ 1 := off.le_one
  constructor <;> change _ ≤ _ <;> dsimp [phiY] <;> linarith

theorem phiY_contMDiff (Y : ℝ) (hY : 4 ≤ Y) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (phiY Y) := by
  exact contMDiff_const.sub (off.contDiff.comp_contMDiff (pY_contMDiff Y hY))

theorem phiY_invariant (Y : ℝ) (g : IntegralGroup) (z : ℍ) :
    phiY Y (g • z) = phiY Y z := by
  simp only [phiY, pY_invariant]

/-- This technical implication is instantiated below from the actual seed, not assumed finally. -/
theorem phiY_eq_one_of_rhoY_eq_one (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : rhoY Y z = 1) : phiY Y z = 1 := by
  have hP : 1 ≤ pY Y z := by simpa only [hz] using rhoY_le_pY Y hY z
  have hzero : off (pY Y z) = 0 := by
    apply off.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist (pY Y z) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pY_nonneg Y z)]
    linarith
  simp only [phiY, hzero, sub_zero]

/-- The fixed actual lower rectangle lies in the plateau for every scale at least four. -/
theorem phiY_eq_one_on_lowerRectangle (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ lowerRectangle) : phiY Y z = 1 :=
  phiY_eq_one_of_rhoY_eq_one Y hY z (rhoY_eq_one_on_lowerRectangle Y hY z hz)

/-- The same plateau also contains the actual canonical domain truncated at height two Y. -/
theorem phiY_eq_one_on_truncated_fd (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ ModularGroup.fd) (hheight : z.im ≤ 2 * Y) : phiY Y z = 1 :=
  phiY_eq_one_of_rhoY_eq_one Y hY z (rhoY_eq_one_on_truncated_fd Y hY z hz hheight)

/-- A nonzero cutoff value is separated from the zero-denominator locus by one quarter. -/
theorem phiY_support_lower (Y : ℝ) :
    Function.support (phiY Y) ⊆ {z : ℍ | (1 / 4 : ℝ) ≤ pY Y z} := by
  intro z hz
  change phiY Y z ≠ 0 at hz
  have hstrict : (1 / 4 : ℝ) < pY Y z := by
    by_contra h
    have hle : pY Y z ≤ (1 / 4 : ℝ) := le_of_not_gt h
    have hone : off (pY Y z) = 1 := by
      apply off.one_of_mem_closedBall
      change dist (pY Y z) 0 ≤ (1 / 4 : ℝ)
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (pY_nonneg Y z)] using hle
    exact hz (by simp only [phiY, hone, sub_self])
  exact hstrict.le

/-- The separation survives closure, so it applies to the actual topological support. -/
theorem phiY_tsupport_lower (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (phiY Y)) : (1 / 4 : ℝ) ≤ pY Y z := by
  have hc : IsClosed {w : ℍ | (1 / 4 : ℝ) ≤ pY Y w} :=
    isClosed_le continuous_const (pY_contMDiff Y hY).continuous
  exact closure_minimal (phiY_support_lower Y) hc hz

theorem pY_ne_zero_on_phiY_tsupport (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (phiY Y)) : periodize (rhoY Y) z ≠ 0 := by
  have h := phiY_tsupport_lower Y hY z hz
  change pY Y z ≠ 0
  linarith

/-- A nonzero actual finsum must have a nonzero actual seed summand. -/
theorem seed_witness_of_pY_ne_zero (Y : ℝ) (z : ℍ) (hz : pY Y z ≠ 0) :
    ∃ g : IntegralGroup, rhoY Y (g • z) ≠ 0 := by
  by_contra h
  have he : ∀ g : IntegralGroup, rhoY Y (g • z) = 0 := by
    intro g
    by_contra hg
    exact h ⟨g, hg⟩
  apply hz
  change (∑ᶠ g : IntegralGroup, rhoY Y (g • z)) = 0
  exact finsum_eq_zero_of_forall_eq_zero he

/-- Compact seed bounds and the actual nonparabolic height formula control the whole orbit sum. -/
theorem pY_support_height_lt (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ Function.support (pY Y)) : z.im < 3 * Y := by
  obtain ⟨g, hg⟩ := seed_witness_of_pY_ne_zero Y z hz
  have hb := rhoY_support_bounds Y hY (g • z) hg
  by_contra h
  have hhigh : 3 * Y ≤ z.im := le_of_not_gt h
  have hparabolic : g 1 0 = 0 := by
    by_contra hc
    have hsmall := GraphInterpolation.nonparabolic_height_le g hc z
    have hrecip : 1 / z.im < (3 / 4 : ℝ) := by
      apply (div_lt_iff₀ z.im_pos).mpr
      nlinarith
    linarith [hb.2.1]
  have he := InitialGap.IntegralOrbitHeight20261016.im_eq_of_lowerLeft_zero g hparabolic z
  linarith [hb.2.2]

theorem pY_tsupport_height_le (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (pY Y)) : z.im ≤ 3 * Y := by
  have hc : IsClosed {w : ℍ | w.im ≤ 3 * Y} :=
    isClosed_le UpperHalfPlane.continuous_im continuous_const
  apply closure_minimal (t := {w : ℍ | w.im ≤ 3 * Y}) ?_ hc hz
  intro w hw
  exact (pY_support_height_lt Y hY w hw).le

theorem phiY_tsupport_height_le (Y : ℝ) (hY : 4 ≤ Y) (z : ℍ)
    (hz : z ∈ tsupport (phiY Y)) : z.im ≤ 3 * Y := by
  have hP : pY Y z ≠ 0 := pY_ne_zero_on_phiY_tsupport Y hY z hz
  exact (pY_support_height_lt Y hY z hP).le

/-- The support is compact after intersection with the actual standard domain, not on all H. -/
theorem phiY_fd_support_isCompact (Y : ℝ) (hY : 4 ≤ Y) :
    IsCompact (ModularGroup.fd ∩ tsupport (phiY Y)) := by
  have hfd : IsClosed (ModularGroup.fd : Set ℍ) := by
    change IsClosed ({z : ℍ | (1 : ℝ) ≤ Complex.normSq (z : ℂ)} ∩
      {z : ℍ | abs z.re ≤ (1 / 2 : ℝ)})
    exact (isClosed_le continuous_const
      (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
      (isClosed_le UpperHalfPlane.continuous_re.abs continuous_const)
  apply (isCompact_supportBox Y).of_isClosed_subset
    (hfd.inter (show IsClosed (tsupport (phiY Y)) from isClosed_closure))
  intro z hz
  have hlow := fd_im_ge_sqrt_three_halves z hz.1
  have hbase := five_sixths_lt_sqrt_three_halves
  refine ⟨?_, ?_, phiY_tsupport_height_le Y hY z hz.2⟩
  · exact hz.1.2.trans (by norm_num)
  · linarith

/-- This actual product is globally smooth even where the original graphLift denominator is zero. -/
theorem actual_cutoffGraphLift_contMDiff (n : ℕ) (Y : ℝ) (hY : 4 ≤ Y)
    (f : OriginalGroup n → ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (cutoffGraphLift n (rhoY Y) (phiY Y) f) :=
  smooth_cutoffGraphLift n (rhoY Y) (phiY Y) f (rhoY_contMDiff Y)
    (rhoY_hasCompactSupport Y hY) (phiY_contMDiff Y hY)
    (pY_ne_zero_on_phiY_tsupport Y hY)

/-- Original congruence automorphy is inherited without changing reduction or the deck convention. -/
theorem actual_cutoffGraphLift_automorphic (n : ℕ) (Y : ℝ)
    (f : OriginalGroup n → ℝ) (h : CongruenceSubgroup.Gamma (3 ^ (n + 1))) (z : ℍ) :
    cutoffGraphLift n (rhoY Y) (phiY Y) f (h • z) =
      cutoffGraphLift n (rhoY Y) (phiY Y) f z :=
  cutoffGraphLift_automorphic n (rhoY Y) (phiY Y) f (phiY_invariant Y) h z

/-- On B this actual cutoff product equals the unchanged original normalized candidate. -/
theorem actual_cutoffGraphLift_eq_graphLift_on_lowerRectangle (n : ℕ) (Y : ℝ)
    (hY : 4 ≤ Y) (f : OriginalGroup n → ℝ) (z : ℍ) (hz : z ∈ lowerRectangle) :
    cutoffGraphLift n (rhoY Y) (phiY Y) f z = graphLift n (rhoY Y) f z := by
  simp only [cutoffGraphLift, phiY_eq_one_on_lowerRectangle Y hY z hz, one_mul]

end
end GraphInterpolation.ConcreteCutoffGeometryV1
