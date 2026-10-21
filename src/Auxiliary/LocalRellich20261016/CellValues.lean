import Auxiliary.LocalRellich20261016.CellAverages
import Auxiliary.LocalRellich20261016.RectangleEstimate

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Auxiliary.LocalRellich20261016

theorem l2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖^2 = ∫ p, (u p)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext p
  simp [real_inner_comm, pow_two]

theorem l2_coe_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (v : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, v i) =ᵐ[μ] fun p => ∑ i ∈ s, v i p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with p hp
    simpa only [Finset.sum_empty, Pi.zero_apply] using hp
  | @insert i s hnot ih =>
    simp only [Finset.sum_insert hnot]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with p hp hq
    simpa only [Pi.add_apply, hq] using hp

variable {a b : Plane} {ι : Type*} [Fintype ι]

theorem Cells.project_ae_cell (C : Cells a b ι)
    (hd : Pairwise (fun i j => Disjoint (C.cell i) (C.cell j)))
    (hm : ∀ i, (rectangleMeasure a b).real (C.cell i) ≠ 0)
    (u : ScalarL2 a b) (i : ι) :
    ∀ᵐ p ∂rectangleMeasure a b, p ∈ C.cell i → C.project u p = C.mean u i := by
  classical
  rw [C.project_eq_sum_means hd hm]
  have hterms : ∀ᵐ p ∂rectangleMeasure a b, ∀ j,
      (C.mean u j • C.indicator j) p =
        C.mean u j * (C.cell j).indicator (fun _ => (1:ℝ)) p := by
    rw [ae_all_iff]
    intro j
    filter_upwards [Lp.coeFn_smul (C.mean u j) (C.indicator j),
      (indicatorConstLp_coeFn (p := 2) (hs := C.measurable j) (hμs := C.finite j) (c := (1:ℝ)))] with p hp hq
    change C.indicator j p = (C.cell j).indicator (fun _ => (1:ℝ)) p at hq
    simpa only [Pi.smul_apply, smul_eq_mul, hq] using hp
  filter_upwards [l2_coe_sum Finset.univ (fun j => C.mean u j • C.indicator j), hterms] with p hp hq
  intro hpi
  rw [hp]
  simp only [Finset.sum_congr rfl (fun j _ => hq j)]
  rw [Finset.sum_eq_single i]
  · simp [hpi]
  · intro j _ hji
    have hpj : p ∉ C.cell j := fun h => Set.disjoint_left.mp (hd hji) h hpi
    simp [hpj]
  · simp

end Auxiliary.LocalRellich20261016
