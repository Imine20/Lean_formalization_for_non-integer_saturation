import Auxiliary.WeakSpectralSmoothing20261016.QuotientKernelV2
import InitialGap.OrbitCount
import Mathlib.Topology.LocallyFinite

noncomputable section
open MeasureTheory UpperHalfPlane
open scoped ENNReal ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.PositiveKernel20261016 InitialGap.RadialRows20261016
open InitialGap.AnalyticDensity20261016

/-- One fixed finite alphabet works on a neighbourhood in BOTH kernel variables. -/
lemma normalizedSeed_joint_locallyFinite (N : ℕ) {R : ℝ} (hR : 0 < R) :
    LocallyFinite (fun h : CongruenceSubgroup.Gamma N =>
      Function.support (fun p : ℍ × ℍ => normalizedSeed R p.1 (h • p.2))) := by
  intro p
  refine ⟨Metric.ball p.1 1 ×ˢ Metric.ball p.2 1,
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self (by norm_num),
      Metric.mem_ball_self (by norm_num)⟩, ?_⟩
  apply Set.Finite.of_injOn (f := fun h : CongruenceSubgroup.Gamma N => h.val) _ _
    (integral_displacement_finite (dist I p.1 + dist I p.2 + 2*(R+1) + 2))
  · intro h hh
    obtain ⟨⟨z,w⟩,hn,hz,hw⟩ := hh
    have hp : pointPair z (h • w) < R := by
      by_contra hnot
      exact hn (normalizedSeed_zero hR z (h • w) (le_of_not_gt hnot))
    have hd := cutoff_dist_bound hR.le z (h • w) hp.le
    have hz' : dist z p.1 < 1 := hz
    have hw' : dist w p.2 < 1 := hw
    have h1 := dist_triangle I p.1 z
    have h2 := dist_triangle I p.2 w
    have h3 := dist_triangle I z (h.val • I)
    have h4 := dist_triangle z (h • w) (h.val • I)
    change dist z (h.val • I) ≤ dist z (h.val • w) + dist (h.val • w) (h.val • I) at h4
    change dist z (h.val • w) ≤ _ at hd
    rw [integral_dist_invariant h.val w I, dist_comm w I] at h4
    rw [dist_comm p.1 z] at h1
    rw [dist_comm p.2 w] at h2
    change dist I (h.val • I) ≤ _
    linarith
  · intro h hh k hk he
    exact Subtype.ext he

/-- Joint ambient smoothness uses rational coordinates, including the diagonal. -/
def jointAmbientSeed (R : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.smoothTransition (1 - ((p.1.1-p.2.1)^2 + (p.1.2-p.2.2)^2) /
    (4*p.1.2*p.2.2) / R)

lemma jointAmbientSeed_smooth (R : ℝ) :
    ContDiffOn ℝ ∞ (jointAmbientSeed R)
      {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < p.1.2 ∧ 0 < p.2.2} := by
  apply Real.smoothTransition.contDiff.comp_contDiffOn
  apply contDiffOn_const.sub
  apply ContDiffOn.div_const
  apply ContDiffOn.div
  · fun_prop
  · fun_prop
  · intro p hp
    have h1 : 0 < p.1.2 := hp.1
    have h2 : 0 < p.2.2 := hp.2
    positivity

lemma jointAmbientSeed_actual (R : ℝ) (z w : ℍ) :
    jointAmbientSeed R ((z.re,z.im),(w.re,w.im)) = smoothSeed R z w := by
  simp only [jointAmbientSeed, smoothSeed, pointPair, complex_dist_sq]

#print axioms normalizedSeed_joint_locallyFinite
end Auxiliary.WeakSpectralSmoothing20261016
