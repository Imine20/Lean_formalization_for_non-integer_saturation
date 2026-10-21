import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Continuous

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace InitialGap.WeakPretraceLimit20261016

/-- Strong L2 convergence supplies an actual strictly increasing AE subsequence.
Countably many representative agreements are intersected before evaluation. -/
theorem exists_ae_representative_subsequence
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} {U : ℕ → α → ℝ}
    (hf : Tendsto f atTop (𝓝 g)) (hU : ∀ n, (f n : α → ℝ) =ᵐ[μ] U n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ q ∂μ, Tendsto (fun n => U (φ n) q) atTop (𝓝 (g q)) := by
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr hU] with q hq heq
  simpa only [heq] using hq

/-- Each fixed Hilbert row has continuous pairing; no global row operator is used. -/
theorem fixed_row_pairing_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → E} {g : E} (hf : Tendsto f atTop (𝓝 g)) (row : E) :
    Tendsto (fun n => inner ℝ row (f n)) atTop (𝓝 (inner ℝ row g)) :=
  tendsto_const_nhds.inner hf

/-- Limit uniqueness extends identities of the approximants. The transform may
vanish. All representative limits come from strong L2 convergence above. -/
theorem coefficient_limit_ae
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} {U : ℕ → α → ℝ}
    {a : ℕ → α → ℝ} {b : α → ℝ} (t : ℝ)
    (hf : Tendsto f atTop (𝓝 g)) (hU : ∀ n, (f n : α → ℝ) =ᵐ[μ] U n)
    (ha : ∀ q, Tendsto (fun n => a n q) atTop (𝓝 (b q)))
    (hid : ∀ n q, a n q = t * U n q) :
    ∀ᵐ q ∂μ, b q = t * g q := by
  obtain ⟨φ, hφ, hlim⟩ := exists_ae_representative_subsequence hf hU
  filter_upwards [hlim] with q hq
  have hleft := (ha q).comp hφ.tendsto_atTop
  have hright := (tendsto_const_nhds (x := t) (f := atTop)).mul hq
  apply tendsto_nhds_unique hleft
  simpa only [hid, Function.comp_def] using hright

end InitialGap.WeakPretraceLimit20261016
