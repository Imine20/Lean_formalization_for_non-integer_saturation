import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Auxiliary.LocalRellich20261016

abbrev Plane := ℝ × ℝ
/-- Actual restricted product Lebesgue measure; no replacement quotient measure. -/
def rectangleMeasure (a b : Plane) : Measure Plane :=
  (volume.prod volume).restrict (Icc a.1 b.1 ×ˢ Icc a.2 b.2)
abbrev ScalarL2 (a b : Plane) := Lp ℝ 2 (rectangleMeasure a b)

variable {a b : Plane} {ι : Type*} [Fintype ι]

/-- A finite collection of measurable, finite-measure cells in the actual rectangle. -/
structure Cells (a b : Plane) (ι : Type*) where
  cell : ι → Set Plane
  measurable : ∀ i, MeasurableSet (cell i)
  finite : ∀ i, rectangleMeasure a b (cell i) ≠ ⊤

def Cells.indicator (C : Cells a b ι) (i : ι) : ScalarL2 a b :=
  indicatorConstLp 2 (C.measurable i) (C.finite i) (1 : ℝ)

def Cells.stepSpace (C : Cells a b ι) : Submodule ℝ (ScalarL2 a b) :=
  Submodule.span ℝ (Set.range C.indicator)

instance (C : Cells a b ι) : FiniteDimensional ℝ C.stepSpace :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The canonical least-squares cell-step approximation on actual scalar L2. -/
def Cells.project (C : Cells a b ι) : ScalarL2 a b →L[ℝ] ScalarL2 a b :=
  C.stepSpace.starProjection

theorem Cells.project_range (C : Cells a b ι) :
    LinearMap.range C.project.toLinearMap = C.stepSpace :=
  Submodule.range_starProjection C.stepSpace

theorem Cells.project_norm_le (C : Cells a b ι) : ‖C.project‖ ≤ 1 :=
  Submodule.starProjection_norm_le C.stepSpace

theorem Cells.project_mem (C : Cells a b ι) (u : ScalarL2 a b) :
    C.project u ∈ C.stepSpace := by
  rw [← C.project_range]
  exact LinearMap.mem_range_self _ u

theorem Cells.project_best (C : Cells a b ι) (u : ScalarL2 a b)
    (v : C.stepSpace) : ‖u - C.project u‖ ≤ ‖u - v‖ := by
  rw [Cells.project, Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range fun x : C.stepSpace => ‖u - x‖) from
    ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩) v

/-- Compactness here is only of each finite-rank cell approximant. -/
theorem Cells.project_compact (C : Cells a b ι) : IsCompactOperator C.project := by
  have hId : IsCompactOperator (fun x : C.stepSpace => x) := by
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, ?_⟩
    exact Metric.closedBall_mem_nhds _ zero_lt_one
  exact (hId.comp_clm C.stepSpace.orthogonalProjection).clm_comp C.stepSpace.subtypeL

end Auxiliary.LocalRellich20261016
