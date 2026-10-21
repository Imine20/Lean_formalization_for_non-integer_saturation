import InitialGap.PrincipalWeakCompactness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Filter Topology

namespace Auxiliary.HilbertWeakContinuity20261016
open Auxiliary.HilbertWeakCompactness20261016

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Algebraic Riesz inverse; no strong continuity is asserted. -/
def rieszInverse (φ : WeakDual ℝ H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ)

@[simp] theorem rieszInverse_weakRiesz (x : H) :
    rieszInverse H (weakRiesz H x) = x :=
  (InnerProductSpace.toDual ℝ H).symm_apply_apply x

omit [CompleteSpace H] in
theorem dualNorm_lowerSemicontinuous :
    LowerSemicontinuous (fun φ : WeakDual ℝ H => ‖WeakDual.toStrongDual φ‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  have hset : (fun φ : WeakDual ℝ H => ‖WeakDual.toStrongDual φ‖) ⁻¹' Set.Iic r =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) r := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall, dist_zero_right]
  rw [hset]
  exact WeakDual.isClosed_closedBall (0 : StrongDual ℝ H) r

variable {H}
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Actual weak extension of a continuous linear map, by its genuine adjoint. -/
def weakMap (T : H →L[ℝ] K) (φ : WeakDual ℝ H) : WeakDual ℝ K :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp T.adjoint)

theorem weakMap_continuous (T : H →L[ℝ] K) : Continuous (weakMap T) := by
  apply WeakDual.continuous_of_continuous_eval
  intro y
  exact WeakDual.eval_continuous (T.adjoint y)

@[simp] theorem weakMap_weakRiesz (T : H →L[ℝ] K) (x : H) :
    weakMap T (weakRiesz H x) = weakRiesz K (T x) := by
  apply DFunLike.ext
  intro y
  change inner ℝ x (T.adjoint y) = inner ℝ (T x) y
  exact T.adjoint_inner_right x y

theorem weakMap_norm_eq (T : H →L[ℝ] K) (φ : WeakDual ℝ H) :
    ‖WeakDual.toStrongDual (weakMap T φ)‖ = ‖T (rieszInverse H φ)‖ := by
  obtain ⟨x, rfl⟩ := weakRiesz_surjective H φ
  rw [weakMap_weakRiesz, rieszInverse_weakRiesz]
  change ‖InnerProductSpace.toDual ℝ K (T x)‖ = ‖T x‖
  exact (InnerProductSpace.toDual ℝ K).norm_map (T x)

/-- Weak lower semicontinuity of the actual target norm. -/
theorem mapNorm_lowerSemicontinuous (T : H →L[ℝ] K) :
    LowerSemicontinuous (fun φ : WeakDual ℝ H => ‖T (rieszInverse H φ)‖) := by
  simpa only [Function.comp_def, weakMap_norm_eq] using
    (dualNorm_lowerSemicontinuous K).comp (weakMap_continuous T)

theorem weakMap_tendsto {ι : Type*} (T : H →L[ℝ] K) (l : Filter ι)
    (u : ι → H) (x : H)
    (h : Tendsto (fun i => weakRiesz H (u i)) l (𝓝 (weakRiesz H x))) :
    Tendsto (fun i => weakRiesz K (T (u i))) l (𝓝 (weakRiesz K (T x))) := by
  simpa only [Function.comp_def, weakMap_weakRiesz] using
    ((weakMap_continuous T).tendsto (weakRiesz H x)).comp h

variable (H)

/-- Every nontrivial eventually norm-bounded filter has an actual weak cluster point. -/
theorem exists_weak_clusterPt {ι : Type*} (l : Filter ι) [NeBot l]
    (u : ι → H) (x : H) (r : ℝ)
    (hbound : ∀ᶠ i in l, u i ∈ Metric.closedBall x r) :
    ∃ y ∈ Metric.closedBall x r,
      ClusterPt (weakRiesz H y) (Filter.map (fun i => weakRiesz H (u i)) l) := by
  have hmap : Filter.map (fun i => weakRiesz H (u i)) l ≤
      𝓟 (weakRiesz H '' Metric.closedBall x r) := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ i in l, weakRiesz H (u i) ∈ weakRiesz H '' Metric.closedBall x r
    exact hbound.mono (fun i hi => ⟨u i, hi, rfl⟩)
  obtain ⟨φ, ⟨y, hy, hφ⟩, hc⟩ :=
    (isCompact_weakRiesz_closedBall H x r).exists_clusterPt hmap
  exact ⟨y, hy, hφ.symm ▸ hc⟩

/-- A nontrivial refining image filter actually converges weakly to a point in the ball. -/
theorem exists_weak_refining_filter {ι : Type*} (l : Filter ι) [NeBot l]
    (u : ι → H) (x : H) (r : ℝ)
    (hbound : ∀ᶠ i in l, u i ∈ Metric.closedBall x r) :
    ∃ y ∈ Metric.closedBall x r, ∃ F : Filter (WeakDual ℝ H),
      F.NeBot ∧ F ≤ Filter.map (fun i => weakRiesz H (u i)) l ∧
        F ≤ 𝓝 (weakRiesz H y) := by
  obtain ⟨y, hy, hc⟩ := exists_weak_clusterPt H l u x r hbound
  exact ⟨y, hy, 𝓝 (weakRiesz H y) ⊓ Filter.map (fun i => weakRiesz H (u i)) l,
    hc, inf_le_right, inf_le_left⟩

end Auxiliary.HilbertWeakContinuity20261016

namespace InitialGap.PrincipalWeakContinuity20261016
open PrincipalGradientHilbertForm20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

abbrev weakScalarInclusion := weakMap (scalarInclusion N)
abbrev weakGradientProjection := weakMap (gradientProjection N)

theorem weakScalarInclusion_continuous : Continuous (weakScalarInclusion N) :=
  weakMap_continuous (scalarInclusion N)

theorem weakGradientProjection_continuous : Continuous (weakGradientProjection N) :=
  weakMap_continuous (gradientProjection N)

@[simp] theorem weakScalarInclusion_weakRiesz (x : HilbertDomain N) :
    weakScalarInclusion N (weakRiesz (HilbertDomain N) x) =
      weakRiesz (PrincipalClosedGradient20261016.ScalarL2 N) (scalarInclusion N x) :=
  weakMap_weakRiesz (scalarInclusion N) x

@[simp] theorem weakGradientProjection_weakRiesz (x : HilbertDomain N) :
    weakGradientProjection N (weakRiesz (HilbertDomain N) x) =
      weakRiesz (PrincipalClosedGradient20261016.VectorL2 N) (gradientProjection N x) :=
  weakMap_weakRiesz (gradientProjection N) x

theorem scalarNorm_lowerSemicontinuous :
    LowerSemicontinuous (fun φ : WeakDual ℝ (HilbertDomain N) =>
      ‖scalarInclusion N (rieszInverse (HilbertDomain N) φ)‖) :=
  mapNorm_lowerSemicontinuous (scalarInclusion N)

theorem gradientNorm_lowerSemicontinuous :
    LowerSemicontinuous (fun φ : WeakDual ℝ (HilbertDomain N) =>
      ‖gradientProjection N (rieszInverse (HilbertDomain N) φ)‖) :=
  mapNorm_lowerSemicontinuous (gradientProjection N)

theorem scalarInclusion_weak_tendsto {ι : Type*} (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (h : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x))) :
    Tendsto (fun i => weakRiesz (PrincipalClosedGradient20261016.ScalarL2 N) (scalarInclusion N (u i))) l
      (𝓝 (weakRiesz (PrincipalClosedGradient20261016.ScalarL2 N) (scalarInclusion N x))) :=
  weakMap_tendsto (scalarInclusion N) l u x h

theorem gradientProjection_weak_tendsto {ι : Type*} (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (h : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x))) :
    Tendsto (fun i => weakRiesz (PrincipalClosedGradient20261016.VectorL2 N) (gradientProjection N (u i))) l
      (𝓝 (weakRiesz (PrincipalClosedGradient20261016.VectorL2 N) (gradientProjection N x))) :=
  weakMap_tendsto (gradientProjection N) l u x h

theorem exists_actual_weak_refining_filter {ι : Type*} (l : Filter ι) [NeBot l]
    (u : ι → HilbertDomain N) (x : HilbertDomain N) (r : ℝ)
    (hbound : ∀ᶠ i in l, u i ∈ Metric.closedBall x r) :
    ∃ y ∈ Metric.closedBall x r, ∃ F : Filter (WeakDual ℝ (HilbertDomain N)),
      F.NeBot ∧ F ≤ Filter.map (fun i => weakRiesz (HilbertDomain N) (u i)) l ∧
        F ≤ 𝓝 (weakRiesz (HilbertDomain N) y) :=
  exists_weak_refining_filter (HilbertDomain N) l u x r hbound

end InitialGap.PrincipalWeakContinuity20261016
