import Auxiliary.LocalRellich20261016.CompactInclusion

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- The concrete grid has square cells whenever the rectangle is a square. -/
theorem square_grid_cells {a b : Plane} (hs : b.1-a.1 = b.2-a.2)
    (n : ℕ) (i : GridIndex n) :
    (cellUpper a b n i).1 - (cellLower a b n i).1 =
      (cellUpper a b n i).2 - (cellLower a b n i).2 := by
  simp only [cellUpper, cellLower, meshPoint_step, hs]

/-- A genuine C1 chart cutoff gives an actual local graph vector, including its derivatives. -/
def cutoffLocalGraph (χ f : Plane → ℝ) (hχ : ContDiff ℝ 1 χ) (hf : ContDiff ℝ 1 f)
    (a b : Plane) : actualH1 a b :=
  ⟨coreTriple (fun p => χ p * f p) (hχ.mul hf) a b,
    core_mem_actualH1 (coreTriple_mem _ (hχ.mul hf) a b)⟩

theorem cutoffLocalGraph_scalar (χ f : Plane → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hf : ContDiff ℝ 1 f) (a b : Plane) :
    (scalarInclusion a b (cutoffLocalGraph χ f hχ hf a b) : Plane → ℝ) =ᵐ[rectangleMeasure a b]
      fun p => χ p * f p :=
  (continuous_mem_rectangleL2 _ (hχ.continuous.mul hf.continuous) a b).coeFn_toLp

theorem cutoffLocalGraph_horizontal (χ f : Plane → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hf : ContDiff ℝ 1 f) (a b : Plane) :
    ((cutoffLocalGraph χ f hχ hf a b).val.2.1 : Plane → ℝ) =ᵐ[rectangleMeasure a b]
      fun p => χ p * dx f p + f p * dx χ p := by
  filter_upwards [(continuous_mem_rectangleL2 _ (continuous_dx _ (hχ.mul hf)) a b).coeFn_toLp] with p hp
  exact hp.trans (dx_cutoff χ f p (hχ.differentiable (by norm_num) p) (hf.differentiable (by norm_num) p))

theorem cutoffLocalGraph_vertical (χ f : Plane → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hf : ContDiff ℝ 1 f) (a b : Plane) :
    ((cutoffLocalGraph χ f hχ hf a b).val.2.2 : Plane → ℝ) =ᵐ[rectangleMeasure a b]
      fun p => χ p * dy f p + f p * dy χ p := by
  filter_upwards [(continuous_mem_rectangleL2 _ (continuous_dy _ (hχ.mul hf)) a b).coeFn_toLp] with p hp
  exact hp.trans (dy_cutoff χ f p (hχ.differentiable (by norm_num) p) (hf.differentiable (by norm_num) p))

/-- A bounded map into this actual graph closure has compact scalar composition.
Constructing the original quotient chart map is a separate source-dependent obligation. -/
theorem local_rellich_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2) (T : E →L[ℝ] actualH1 a b) :
    IsCompactOperator ((scalarInclusion a b).comp T) :=
  (actual_local_rellich hx hy).comp_clm T

end Auxiliary.LocalRellich20261016
