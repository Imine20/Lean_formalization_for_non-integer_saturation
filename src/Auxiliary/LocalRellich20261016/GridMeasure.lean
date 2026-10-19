import Auxiliary.LocalRellich20261016.UniformGrid

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

def cellLower (a b : Plane) (n : ℕ) (i : GridIndex n) : Plane :=
  (meshPoint a.1 b.1 n i.1.val, meshPoint a.2 b.2 n i.2.val)
def cellUpper (a b : Plane) (n : ℕ) (i : GridIndex n) : Plane :=
  (meshPoint a.1 b.1 n (i.1.val+1), meshPoint a.2 b.2 n (i.2.val+1))

theorem gridCell_restrict {a b : Plane} (hab : a ≤ b) (n : ℕ) (i : GridIndex n) :
    (rectangleMeasure a b).restrict (gridCell a b n i) =
      rectangleMeasure (cellLower a b n i) (cellUpper a b n i) := by
  rw [rectangleMeasure, Measure.restrict_restrict_of_subset
    ((gridCell_subset hab n i).trans (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)),
    rectangleMeasure_Ioc]
  rfl

theorem gridCell_mass {a b : Plane} (hab : a ≤ b) (n : ℕ) (i : GridIndex n) :
    (rectangleMeasure a b).real (gridCell a b n i) =
      ((b.1-a.1)/(n+1:ℕ))*((b.2-a.2)/(n+1:ℕ)) := by
  have he : (rectangleMeasure a b).real (gridCell a b n i) =
      ((rectangleMeasure a b).restrict (gridCell a b n i)).real univ := by
    simp [Measure.real]
  rw [he, gridCell_restrict hab]
  dsimp only [cellLower, cellUpper]
  rw [rectangle_mass (meshPoint_mono hab.1 n (Nat.le_succ _))
    (meshPoint_mono hab.2 n (Nat.le_succ _))]
  simp only [cellUpper, cellLower, meshPoint_step]

theorem gridCell_mass_pos {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2)
    (n : ℕ) (i : GridIndex n) : 0 < (rectangleMeasure a b).real (gridCell a b n i) := by
  rw [gridCell_mass ⟨hx.le,hy.le⟩]
  exact mul_pos (div_pos (sub_pos.mpr hx) (by positivity))
    (div_pos (sub_pos.mpr hy) (by positivity))

theorem grid_integral_sum {a b : Plane} (hab : a ≤ b) (n : ℕ)
    (g : Plane → ℝ) (hg : Integrable g (rectangleMeasure a b)) :
    (∫ p, g p ∂rectangleMeasure a b) =
      ∑ i : GridIndex n, ∫ p in gridCell a b n i, g p ∂rectangleMeasure a b := by
  have hm : (rectangleMeasure a b).restrict (⋃ i : GridIndex n, gridCell a b n i) =
      rectangleMeasure a b := by
    rw [gridCell_union hab, rectangleMeasure_Ioc, Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioc)]
    simp
  calc
    _ = ∫ p in ⋃ i : GridIndex n, gridCell a b n i, g p ∂rectangleMeasure a b := by rw [hm]
    _ = _ := integral_iUnion_fintype (gridCell_measurable a b n) (gridCell_disjoint hab n)
      (fun _ => hg.restrict)

end Auxiliary.LocalRellich20261016
