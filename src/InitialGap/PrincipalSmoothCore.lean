import InitialGap.GenericSmoothCore
import InitialGap.PrincipalSmoothAtlas
import InitialGap.PrincipalContinuousCore

/-! Actual smooth compact core on the SAME principal orbit quotient and
SAME canonical measure. All geometric and measure conditions are discharged
by the actual quotient theorems; no supplied smoothness or density witness. -/
open MeasureTheory Set Topology
open scoped Manifold ContDiff
namespace InitialGap.PrincipalSmoothCore20261016
open AnalyticDensity20261016 PrincipalProperAction20261016
open PrincipalChartMeasure20261016 PrincipalContinuousCore20261016
open PrincipalSmoothAtlas20261016 GenericSmoothCore20261016
noncomputable section

/-- Actual smooth compact-support approximation of EVERY scalar L2 function
on the original principal quotient at levels at least three. -/
theorem exists_principal_smooth_compact_L2_approx (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
    (f : PrincipalSurface N → ℝ) (hf : MemLp f 2 (principalBundleMeasure N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : PrincipalSurface N → ℝ,
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      MemLp g 2 (principalBundleMeasure N) ∧
        eLpNorm (f-g) 2 (principalBundleMeasure N) ≤ ENNReal.ofReal ε := by
  letI : T2Space (PrincipalSurface N) := principalSurface_t2 N
  letI : BorelSpace (PrincipalSurface N) := principalSurface_borelSpace N
  letI : NormalSpace (PrincipalSurface N) := inferInstance
  letI : SigmaCompactSpace (PrincipalSurface N) := inferInstance
  have hhalf : ENNReal.ofReal (ε/2) ≠ 0 := ne_of_gt (by positivity)
  obtain ⟨v,hv,hvc,hvm,hfv⟩ :=
    exists_continuous_compact_L2_approx N f hf (ε := ENNReal.ofReal (ε/2)) hhalf
  obtain ⟨g,hg,hgc,hgm,hvg⟩ :=
    exists_smooth_compact_L2_approx_of_continuous 𝓘(ℝ,ℂ)
      (principalBundleMeasure N) v hv hvc (ε := ENNReal.ofReal (ε/2)) hhalf
  refine ⟨g,hg,hgc,hgm,?_⟩
  have hid : f-g = (f-v)+(v-g) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [hid]
  calc
    eLpNorm ((f-v)+(v-g)) 2 (principalBundleMeasure N) ≤
        eLpNorm (f-v) 2 (principalBundleMeasure N) +
          eLpNorm (v-g) 2 (principalBundleMeasure N) :=
      eLpNorm_add_le (hf.sub hvm).1 (hvm.sub hgm).1 (by norm_num)
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add hfv hvg
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The actual scalar L2 smooth compact core, on the original quotient and
canonical measure. Membership uses an actual smooth function representative. -/
def principalSmoothCompactCore (N : ℕ) [NeZero N] [Fact (3 ≤ N)] :
    Set (Lp ℝ 2 (principalBundleMeasure N)) :=
  {u | ∃ g : PrincipalSurface N → ℝ,
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      ∃ hg : MemLp g 2 (principalBundleMeasure N), hg.toLp g = u}

/-- Genuine density in the scalar L2 norm topology, rather than an assumed
core, compact global quotient, or chart-only approximation statement. -/
theorem principal_smooth_compact_core_dense (N : ℕ) [NeZero N] [Fact (3 ≤ N)] :
    Dense (principalSmoothCompactCore N) := by
  apply Metric.dense_iff.mpr
  intro u r hr
  obtain ⟨g,hg,hgc,hgm,herr⟩ :=
    exists_principal_smooth_compact_L2_approx N u (Lp.memLp u)
      (ε := r/2) (by linarith)
  have hed : edist u (hgm.toLp g) ≤ ENNReal.ofReal (r/2) := by
    rw [← Lp.toLp_coeFn u (Lp.memLp u),Lp.edist_toLp_toLp]
    exact herr
  have hd : dist u (hgm.toLp g) ≤ r/2 := by
    rw [Lp.dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  refine ⟨hgm.toLp g,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_comm] using lt_of_le_of_lt hd (by linarith)
  · exact ⟨g,hg,hgc,hgm,rfl⟩

end
end InitialGap.PrincipalSmoothCore20261016
