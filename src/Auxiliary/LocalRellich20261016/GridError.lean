import Auxiliary.LocalRellich20261016.ActualGraph
import Auxiliary.LocalRellich20261016.CellValues
import Auxiliary.LocalRellich20261016.GridMeasure

noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- The actual cell mean estimate transported to the ambient rectangle's L2 representatives. -/
theorem grid_cell_core_estimate {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2)
    (n : ℕ) (u : GraphAmbient a b) (hu : u ∈ actualCoreGraph a b) (i : GridIndex n) :
    (∫ p in gridCell a b n i,
      (u.1 p - (uniformCells a b n).mean u.1 i)^2 ∂rectangleMeasure a b) ≤
      2*((b.1-a.1)/(n+1:ℕ))^2 *
        (∫ p in gridCell a b n i, (u.2.1 p)^2 ∂rectangleMeasure a b) +
      2*((b.2-a.2)/(n+1:ℕ))^2 *
        (∫ p in gridCell a b n i, (u.2.2 p)^2 ∂rectangleMeasure a b) := by
  obtain ⟨f,hf,huf,hux,huy⟩ := hu
  let l := cellLower a b n i
  let r := cellUpper a b n i
  let ν := rectangleMeasure l r
  have he : (rectangleMeasure a b).restrict (gridCell a b n i) = ν :=
    gridCell_restrict ⟨hx.le,hy.le⟩ n i
  have huf' : (u.1 : Plane → ℝ) =ᵐ[ν] f := by
    rw [← he]; exact ae_restrict_of_ae huf
  have hux' : (u.2.1 : Plane → ℝ) =ᵐ[ν] dx f := by
    rw [← he]; exact ae_restrict_of_ae hux
  have huy' : (u.2.2 : Plane → ℝ) =ᵐ[ν] dy f := by
    rw [← he]; exact ae_restrict_of_ae huy
  have hm : (uniformCells a b n).mean u.1 i = (∫ p, f p ∂ν) / ν.real univ := by
    unfold Cells.mean
    change (∫ p in gridCell a b n i, u.1 p ∂rectangleMeasure a b) /
      (rectangleMeasure a b).real (gridCell a b n i) = _
    have hmass : (rectangleMeasure a b).real (gridCell a b n i) = ν.real univ := by
      rw [← he]; simp [Measure.real]
    rw [hmass, he, integral_congr_ae huf']
  rw [hm, he]
  have hp := rectangle_poincare f hf (meshPoint_strict hx n i.1.val)
    (meshPoint_strict hy n i.2.val)
  dsimp only at hp
  have hid : (∫ p, (u.1 p - (∫ p, f p ∂ν) / ν.real univ)^2 ∂ν) =
      ∫ p, (f p - (∫ p, f p ∂ν) / ν.real univ)^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [huf'] with p hp
    rw [hp]
  have hidx : (∫ p, (u.2.1 p)^2 ∂ν) = ∫ p, (dx f p)^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hux'] with p hp
    rw [hp]
  have hidy : (∫ p, (u.2.2 p)^2 ∂ν) = ∫ p, (dy f p)^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [huy'] with p hp
    rw [hp]
  rw [hid, hidx, hidy]
  simpa only [ν, l, r, cellLower, cellUpper, meshPoint_step] using hp

/-- Summed Poincare error for the genuine C1 graph and the concrete finite grid. -/
theorem grid_core_error_sq {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2)
    (n : ℕ) (u : GraphAmbient a b) (hu : u ∈ actualCoreGraph a b) :
    ‖u.1 - (uniformCells a b n).project u.1‖^2 ≤
      2*((b.1-a.1)/(n+1:ℕ))^2 * ‖u.2.1‖^2 +
      2*((b.2-a.2)/(n+1:ℕ))^2 * ‖u.2.2‖^2 := by
  let C := uniformCells a b n
  let μ := rectangleMeasure a b
  have hd : Pairwise (fun i j => Disjoint (C.cell i) (C.cell j)) := gridCell_disjoint ⟨hx.le,hy.le⟩ n
  have hm : ∀ i, μ.real (C.cell i) ≠ 0 := fun i => ne_of_gt (gridCell_mass_pos hx hy n i)
  have hs (i : GridIndex n) :
      (∫ p in C.cell i, ((u.1 - C.project u.1) p)^2 ∂μ) =
        ∫ p in C.cell i, (u.1 p - C.mean u.1 i)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub u.1 (C.project u.1)),
      ae_restrict_of_ae (C.project_ae_cell hd hm u.1 i), ae_restrict_mem (C.measurable i)] with p hp hq hr
    simp only [hp, Pi.sub_apply, hq hr]
  rw [l2_norm_sq, grid_integral_sum ⟨hx.le,hy.le⟩ n _
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))]
  change (∑ i : GridIndex n, ∫ p in C.cell i, ((u.1 - C.project u.1) p)^2 ∂μ) ≤ _
  simp_rw [hs]
  have hsum := Finset.sum_le_sum (fun (i : GridIndex n) (_ : i ∈ Finset.univ) =>
    grid_cell_core_estimate hx hy n u hu i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← grid_integral_sum ⟨hx.le,hy.le⟩ n _
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)),
    ← grid_integral_sum ⟨hx.le,hy.le⟩ n _
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)),
    ← l2_norm_sq, ← l2_norm_sq] at hsum
  exact hsum

end Auxiliary.LocalRellich20261016
