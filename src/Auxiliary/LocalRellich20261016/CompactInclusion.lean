import Auxiliary.LocalRellich20261016.GridError

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Auxiliary.LocalRellich20261016

/-- A uniform error rate for the max product norm on the actual coordinate graph. -/
def gridRate (a b : Plane) (n : ℕ) : ℝ :=
  2 * ((b.1-a.1)+(b.2-a.2)) / (n+1:ℕ)

theorem gridRate_nonneg {a b : Plane} (hab : a ≤ b) (n : ℕ) : 0 ≤ gridRate a b n := by
  unfold gridRate
  exact div_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (sub_nonneg.mpr hab.1) (sub_nonneg.mpr hab.2))) (by positivity)

theorem grid_core_error {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2)
    (n : ℕ) (u : GraphAmbient a b) (hu : u ∈ actualCoreGraph a b) :
    ‖u.1 - (uniformCells a b n).project u.1‖ ≤ gridRate a b n * ‖u‖ := by
  have he := grid_core_error_sq hx hy n u hu
  have hnx : ‖u.2.1‖ ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
  have hny : ‖u.2.2‖ ≤ ‖u‖ := (norm_snd_le u.2).trans (norm_snd_le u)
  have hsx : ‖u.2.1‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) hnx 2
  have hsy : ‖u.2.2‖^2 ≤ ‖u‖^2 := pow_le_pow_left₀ (norm_nonneg _) hny 2
  have h1 := mul_le_mul_of_nonneg_left hsx (show 0 ≤ 2*((b.1-a.1)/(n+1:ℕ))^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsy (show 0 ≤ 2*((b.2-a.2)/(n+1:ℕ))^2 by positivity)
  have hc : gridRate a b n = 2*((b.1-a.1)/(n+1:ℕ) + (b.2-a.2)/(n+1:ℕ)) := by
    unfold gridRate; ring
  have ha : 0 ≤ (b.1-a.1)/(n+1:ℕ) := div_nonneg (sub_nonneg.mpr hx.le) (by positivity)
  have hb : 0 ≤ (b.2-a.2)/(n+1:ℕ) := div_nonneg (sub_nonneg.mpr hy.le) (by positivity)
  have algebra : ∀ (e x y z r s : ℝ), 0 ≤ e → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      e^2 ≤ 2*x^2*r + 2*y^2*s → r ≤ z^2 → s ≤ z^2 → e ≤ 2*(x+y)*z := by
    intro e x y z r s he hx hy hz h h1 h2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*x^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*y^2 by positivity)
    have h5 : 0 ≤ x*y*z^2 := mul_nonneg (mul_nonneg hx hy) (sq_nonneg z)
    apply (sq_le_sq₀ he (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hx hy)) hz)).mp
    nlinarith only [h,h3,h4,h5,sq_nonneg (x*z),sq_nonneg (y*z)]
  rw [hc]
  exact algebra _ _ _ _ _ _ (norm_nonneg _) ha hb (norm_nonneg _) he hsx hsy

/-- The same concrete approximation estimate extends to the closure by continuity. -/
theorem grid_closed_error {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2)
    (n : ℕ) (u : actualH1 a b) :
    ‖scalarInclusion a b u - (uniformCells a b n).project (scalarInclusion a b u)‖ ≤
      gridRate a b n * ‖u‖ := by
  have hc : IsClosed {v : GraphAmbient a b |
      ‖v.1 - (uniformCells a b n).project v.1‖ ≤ gridRate a b n * ‖v‖} :=
    isClosed_le (continuous_fst.sub ((uniformCells a b n).project.continuous.comp continuous_fst)).norm
      (continuous_const.mul continuous_norm)
  have hs : (actualCoreGraph a b : Set (GraphAmbient a b)) ⊆
      {v | ‖v.1 - (uniformCells a b n).project v.1‖ ≤ gridRate a b n * ‖v‖} :=
    fun v hv => grid_core_error hx hy n v hv
  exact (closure_minimal hs hc) u.property

def gridApproximation (a b : Plane) (n : ℕ) : actualH1 a b →L[ℝ] ScalarL2 a b :=
  (uniformCells a b n).project.comp (scalarInclusion a b)

theorem gridApproximation_finiteRange (a b : Plane) (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (gridApproximation a b n).toLinearMap) := by
  apply Submodule.finiteDimensional_of_le (S₂ := (uniformCells a b n).stepSpace)
  rintro v ⟨u,rfl⟩
  exact (uniformCells a b n).project_mem (scalarInclusion a b u)

theorem gridApproximation_compact (a b : Plane) (n : ℕ) :
    IsCompactOperator (gridApproximation a b n) :=
  (uniformCells a b n).project_compact.comp_clm (scalarInclusion a b)

theorem gridApproximation_error {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2)
    (n : ℕ) : ‖scalarInclusion a b - gridApproximation a b n‖ ≤ gridRate a b n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (gridRate_nonneg ⟨hx.le,hy.le⟩ n)
  intro u
  exact grid_closed_error hx hy n u

theorem gridRate_tendsto (a b : Plane) : Tendsto (gridRate a b) atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_const_div_atTop_nhds_zero_nat (2*((b.1-a.1)+(b.2-a.2))))

theorem gridApproximation_tendsto {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2) :
    Tendsto (gridApproximation a b) atTop (𝓝 (scalarInclusion a b)) := by
  have hnorm : Tendsto (fun n => ‖gridApproximation a b n - scalarInclusion a b‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg (gridApproximation a b n - scalarInclusion a b)) _ (gridRate_tendsto a b)
    intro n
    exact (norm_sub_rev (gridApproximation a b n) (scalarInclusion a b)).trans_le
      (gridApproximation_error hx hy n)
  exact (tendsto_iff_norm_sub_tendsto_zero (f := gridApproximation a b)
    (b := scalarInclusion a b)).mpr hnorm

/-- Bounded-rectangle local Rellich: the scalar map of the closure of the genuine
C1 coordinate-gradient graph is compact, by actual finite-grid approximation.
This asserts no global quotient or cusp compactness. -/
theorem actual_local_rellich {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2) :
    IsCompactOperator (scalarInclusion a b) :=
  isCompactOperator_of_tendsto (gridApproximation_tendsto hx hy)
    (Eventually.of_forall (gridApproximation_compact a b))

end Auxiliary.LocalRellich20261016
