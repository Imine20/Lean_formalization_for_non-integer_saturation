import Auxiliary.LocalRellich20261016.RectangleEstimate

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- Ambient scalar and two coordinate L2 spaces, with their product graph norm. -/
abbrev GraphAmbient (a b : Plane) := ScalarL2 a b × (ScalarL2 a b × ScalarL2 a b)

/-- The genuine C1 coordinate-gradient graph before closure. -/
def actualCoreGraph (a b : Plane) : Submodule ℝ (GraphAmbient a b) where
  carrier := {u | ∃ f : Plane → ℝ, ContDiff ℝ 1 f ∧
    (u.1 : Plane → ℝ) =ᵐ[rectangleMeasure a b] f ∧
    (u.2.1 : Plane → ℝ) =ᵐ[rectangleMeasure a b] dx f ∧
    (u.2.2 : Plane → ℝ) =ᵐ[rectangleMeasure a b] dy f}
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_, ?_, ?_⟩
    · exact Lp.coeFn_zero _ _ _
    · filter_upwards [Lp.coeFn_zero ℝ 2 (rectangleMeasure a b)] with p hp
      change (0 : ScalarL2 a b) p = fderiv ℝ (fun _ : Plane => (0:ℝ)) p (1,0)
      change (0 : ScalarL2 a b) p = (0 : ℝ) at hp
      simpa only [fderiv_const_apply, ContinuousLinearMap.zero_apply] using hp
    · filter_upwards [Lp.coeFn_zero ℝ 2 (rectangleMeasure a b)] with p hp
      change (0 : ScalarL2 a b) p = fderiv ℝ (fun _ : Plane => (0:ℝ)) p (0,1)
      change (0 : ScalarL2 a b) p = (0 : ℝ) at hp
      simpa only [fderiv_const_apply, ContinuousLinearMap.zero_apply] using hp
  add_mem' := by
    rintro u v ⟨f,hf,hu,hux,huy⟩ ⟨g,hg,hv,hvx,hvy⟩
    refine ⟨f+g, hf.add hg, ?_, ?_, ?_⟩
    · exact (Lp.coeFn_add _ _).trans (hu.add hv)
    · filter_upwards [Lp.coeFn_add u.2.1 v.2.1, hux, hvx] with p hp hfp hgp
      change (u.2.1 + v.2.1) p = dx (f+g) p
      rw [hp]
      simp only [Pi.add_apply, hfp, hgp, dx,
        fderiv_add (hf.differentiable (by norm_num) p) (hg.differentiable (by norm_num) p),
        ContinuousLinearMap.add_apply]
    · filter_upwards [Lp.coeFn_add u.2.2 v.2.2, huy, hvy] with p hp hfp hgp
      change (u.2.2 + v.2.2) p = dy (f+g) p
      rw [hp]
      simp only [Pi.add_apply, hfp, hgp, dy,
        fderiv_add (hf.differentiable (by norm_num) p) (hg.differentiable (by norm_num) p),
        ContinuousLinearMap.add_apply]
  smul_mem' := by
    rintro r u ⟨f,hf,hu,hux,huy⟩
    refine ⟨r • f, hf.const_smul r, ?_, ?_, ?_⟩
    · exact (Lp.coeFn_smul _ _).trans (hu.const_smul r)
    · filter_upwards [Lp.coeFn_smul r u.2.1, hux] with p hp hfp
      change (r • u.2.1) p = dx (r • f) p
      rw [hp]
      simp only [Pi.smul_apply, hfp, dx,
        fderiv_const_smul (hf.differentiable (by norm_num) p) r,
        ContinuousLinearMap.smul_apply]
    · filter_upwards [Lp.coeFn_smul r u.2.2, huy] with p hp hfp
      change (r • u.2.2) p = dy (r • f) p
      rw [hp]
      simp only [Pi.smul_apply, hfp, dy,
        fderiv_const_smul (hf.differentiable (by norm_num) p) r,
        ContinuousLinearMap.smul_apply]

/-- Local H1 is the closure of the actual C1 coordinate-gradient graph.
It is not the original quotient domain. No desired estimate enters this definition. -/
def actualH1 (a b : Plane) : Submodule ℝ (GraphAmbient a b) :=
  (actualCoreGraph a b).topologicalClosure

instance (a b : Plane) : CompleteSpace (actualH1 a b) :=
  (actualCoreGraph a b).isClosed_topologicalClosure.completeSpace_coe

/-- The actual scalar inclusion from the closed coordinate-gradient graph. -/
def scalarInclusion (a b : Plane) : actualH1 a b →L[ℝ] ScalarL2 a b :=
  (ContinuousLinearMap.fst ℝ (ScalarL2 a b) (ScalarL2 a b × ScalarL2 a b)).comp
    (actualH1 a b).subtypeL

theorem scalarInclusion_apply (a b : Plane) (u : actualH1 a b) :
    scalarInclusion a b u = u.val.1 := rfl

theorem core_mem_actualH1 {a b : Plane} {u : GraphAmbient a b}
    (hu : u ∈ actualCoreGraph a b) : u ∈ actualH1 a b :=
  (actualCoreGraph a b).le_topologicalClosure hu

/-- Actual continuous functions, including both C1 derivatives, give real L2 elements. -/
theorem continuous_mem_rectangleL2 (g : Plane → ℝ) (hg : Continuous g) (a b : Plane) :
    MemLp g 2 (rectangleMeasure a b) := by
  exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (continuous_rectangle_integrable _ (hg.pow 2) a b)

def continuousL2 (g : Plane → ℝ) (hg : Continuous g) (a b : Plane) : ScalarL2 a b :=
  (continuous_mem_rectangleL2 g hg a b).toLp g

def coreTriple (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (a b : Plane) : GraphAmbient a b :=
  (continuousL2 f hf.continuous a b,
    continuousL2 (dx f) (continuous_dx f hf) a b,
    continuousL2 (dy f) (continuous_dy f hf) a b)

theorem coreTriple_mem (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (a b : Plane) :
    coreTriple f hf a b ∈ actualCoreGraph a b := by
  exact ⟨f, hf, (continuous_mem_rectangleL2 f hf.continuous a b).coeFn_toLp,
    (continuous_mem_rectangleL2 (dx f) (continuous_dx f hf) a b).coeFn_toLp,
    (continuous_mem_rectangleL2 (dy f) (continuous_dy f hf) a b).coeFn_toLp⟩

end Auxiliary.LocalRellich20261016
