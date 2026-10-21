import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Compactness.SigmaCompact

/-! Genuine smooth compact-support approximation, proved using the existing
smooth partition-of-unity theorem and an actual compact smooth cutoff.
This file supplies intermediate generic facts, not an assumed density input. -/
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace InitialGap.GenericSmoothCore20261016
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Genuine smooth uniform approximation from continuity, by local constants
inside convex pointwise balls and a proved smooth partition of unity. -/
theorem exists_smooth_uniform_approx (f : M → ℝ) (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ x, ‖g x - f x‖ < δ := by
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I
    (t := fun x => Metric.ball (f x) δ) (fun x => convex_ball (f x) δ) (by
      intro x
      refine ⟨f x,?_⟩
      have hn : f ⁻¹' Metric.ball (f x) δ ∈ 𝓝 x :=
        hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f x) hδ)
      filter_upwards [hn] with y hy
      simpa only [Set.mem_preimage,Metric.mem_ball,dist_comm] using hy)
  exact ⟨g,g.contMDiff,fun x => by
    simpa only [Metric.mem_ball,dist_eq_norm] using hg x⟩

/-- A continuous compactly supported function admits genuinely smooth,
compactly supported uniform approximants. Compactness is derived by an
actual smooth cutoff equal to one on the ORIGINAL topological support. -/
theorem exists_smooth_compact_uniform_approx [LocallyCompactSpace M] [NormalSpace M]
    (f : M → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      ∀ x, ‖g x - f x‖ < δ := by
  obtain ⟨v,hv,hvf⟩ := exists_smooth_uniform_approx I f hf hδ
  obtain ⟨K,hK,hfK⟩ := exists_compact_superset hc.isCompact
  obtain ⟨χ,hχone,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (isClosed_tsupport f) hfK
  have hχcompact : HasCompactSupport (χ : M → ℝ) :=
    HasCompactSupport.intro hK hχzero
  have hχone' (x : M) (hx : x ∈ tsupport f) : χ x = 1 :=
    hχone.self_of_nhdsSet x hx
  refine ⟨fun x => χ x * v x,χ.contMDiff.mul hv,hχcompact.mul_right,?_⟩
  intro x
  have hid : χ x * v x - f x = χ x * (v x - f x) := by
    by_cases hx : x ∈ tsupport f
    · rw [hχone' x hx]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  have hχnorm : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hχrange x).1]
    exact (hχrange x).2
  rw [hid,norm_mul]
  calc
    ‖χ x‖ * ‖v x-f x‖ ≤ 1 * ‖v x-f x‖ :=
      mul_le_mul_of_nonneg_right hχnorm (norm_nonneg _)
    _ = ‖v x-f x‖ := one_mul _
    _ < δ := hvf x

/-- Finite measure turns genuine smooth compact-support uniform
approximation into genuine L2 approximation. No L2-density premise. -/
theorem exists_smooth_compact_L2_approx_of_continuous
    [LocallyCompactSpace M] [NormalSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ]
    (f : M → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      MemLp g 2 μ ∧ eLpNorm (f-g) 2 μ ≤ ε := by
  have hmass : μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  obtain ⟨δ,hδ,hδerr⟩ := ENNReal.exists_nnreal_pos_mul_lt hmass hε
  obtain ⟨g,hg,hgc,hgf⟩ := exists_smooth_compact_uniform_approx I f hf hc
    (δ := (δ : ℝ)) (by exact_mod_cast hδ)
  have hgm : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
  refine ⟨g,hg,hgc,hgm,?_⟩
  have hbound : eLpNorm (f-g) 2 μ ≤
      (δ : ℝ≥0∞) * μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
    have hb : ∀ᵐ x ∂μ, ‖(f-g) x‖ ≤ (δ : ℝ) := by
      filter_upwards [] with x
      simpa only [Pi.sub_apply,norm_sub_rev] using (hgf x).le
    simpa only [ENNReal.ofReal_coe_nnreal,mul_comm] using
      (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
        (hf.aestronglyMeasurable.sub hgm.aestronglyMeasurable) hb)
  exact hbound.trans hδerr.le

end
end InitialGap.GenericSmoothCore20261016
