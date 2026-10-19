import InitialGap.PrincipalWeakContinuity
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.CompleteSeparated

noncomputable section
open Filter Topology

namespace Auxiliary.HilbertCompactWeak20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong convergence implies convergence in the actual Riesz weak topology. -/
theorem weakRiesz_continuous : Continuous (weakRiesz H) := by
  apply WeakDual.continuous_of_continuous_eval
  intro y
  change Continuous (fun x : H => inner ℝ x y)
  exact continuous_id.inner continuous_const

@[simp] theorem weakRiesz_rieszInverse (φ : WeakDual ℝ H) :
    weakRiesz H (rieszInverse H φ) = φ := by
  obtain ⟨x, rfl⟩ := weakRiesz_surjective H φ
  rw [rieszInverse_weakRiesz]

variable {H}
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Compact operators send an eventually norm-bounded weakly convergent filter to a
strongly convergent filter. The norm bound is explicit for arbitrary filters. -/
theorem compact_map_tendsto_of_weak {ι : Type*}
    (C : H →L[ℝ] K) (hC : IsCompactOperator C)
    (l : Filter ι) (u : ι → H) (x : H) (r : ℝ)
    (hbound : ∀ᶠ i in l, u i ∈ Metric.closedBall (0 : H) r)
    (hweak : Tendsto (fun i => weakRiesz H (u i)) l (𝓝 (weakRiesz H x))) :
    Tendsto (fun i => C (u i)) l (𝓝 (C x)) := by
  obtain ⟨s, hs, hsub⟩ :=
    hC.image_closedBall_subset_compact (f := C.toLinearMap) r
  have hmem : ∀ᶠ i in l, C (u i) ∈ s :=
    hbound.mono (fun i hi => hsub ⟨u i, hi, rfl⟩)
  have hw := weakMap_tendsto C l u x hweak
  apply hs.tendsto_nhds_of_unique_mapClusterPt hmem
  intro z _ hz
  have hzweak : MapClusterPt (weakRiesz K z) l (fun i => weakRiesz K (C (u i))) := by
    simpa only [Function.comp_def] using
      hz.continuousAt_comp (weakRiesz_continuous K).continuousAt
  apply weakRiesz_injective K
  exact eq_of_nhds_neBot (hzweak.clusterPt.neBot.mono (inf_le_inf_left _ hw))

/-- The same theorem on the actual refining filter of weak Riesz functionals.
It does not select a subsequence or a subnet of the original index set. -/
theorem compact_map_tendsto_rieszInverse
    (C : H →L[ℝ] K) (hC : IsCompactOperator C)
    (F : Filter (WeakDual ℝ H)) (x : H) (r : ℝ)
    (hbound : ∀ᶠ φ in F, rieszInverse H φ ∈ Metric.closedBall (0 : H) r)
    (hweak : F ≤ 𝓝 (weakRiesz H x)) :
    Tendsto (fun φ => C (rieszInverse H φ)) F (𝓝 (C x)) := by
  apply compact_map_tendsto_of_weak C hC F (rieszInverse H) x r hbound
  simpa only [weakRiesz_rieszInverse, Function.id_def] using
    (show Tendsto id F (𝓝 (weakRiesz H x)) from hweak)

end Auxiliary.HilbertCompactWeak20261016

namespace Auxiliary.CompactBoundedBelow20261016

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact operator which is bounded below on a complete normed domain forces
that domain to be finite-dimensional. No statement about a larger ambient space follows. -/
theorem finiteDimensional_of_compact_bound
    (C : E →L[ℝ] F) (hC : IsCompactOperator C) (k : NNReal)
    (hbound : ∀ x : E, ‖x‖ ≤ k * ‖C x‖) : FiniteDimensional ℝ E := by
  have he : IsClosedEmbedding C := (C.isUniformEmbedding_of_bound hbound).isClosedEmbedding
  obtain ⟨s, hs, hsub⟩ :=
    hC.image_closedBall_subset_compact (f := C.toLinearMap) (1 : ℝ)
  have hpre : IsCompact (C ⁻¹' s) := he.isCompact_preimage hs
  apply FiniteDimensional.of_isCompact_closedBall ℝ (show (0 : ℝ) < 1 by norm_num)
    (c := (0 : E))
  exact hpre.of_isClosed_subset Metric.isClosed_closedBall
    (fun x hx => hsub ⟨x, hx, rfl⟩)

/-- Closed-subspace form. Compactness and a genuine lower bound are natural
operator hypotheses; finite dimension is derived, not supplied. -/
theorem finiteDimensional_submodule_of_compact_bound
    (C : E →L[ℝ] F) (hC : IsCompactOperator C)
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (k : NNReal)
    (hbound : ∀ x : S, ‖x‖ ≤ k * ‖C x‖) : FiniteDimensional ℝ S := by
  letI : CompleteSpace S := hS.isComplete.completeSpace_coe
  exact finiteDimensional_of_compact_bound (C.comp S.subtypeL)
    (hC.comp_clm S.subtypeL) k hbound

end Auxiliary.CompactBoundedBelow20261016

namespace InitialGap.PrincipalCompactWeak20261016
open PrincipalGradientHilbertForm20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Conditional operator interface on the same actual principal Hilbert graph domain.
Actual quotient restriction compactness must still be proved separately. -/
theorem actual_compact_map_tendsto {ι : Type*}
    (C : HilbertDomain N →L[ℝ] K) (hC : IsCompactOperator C)
    (l : Filter ι) (u : ι → HilbertDomain N) (x : HilbertDomain N) (r : ℝ)
    (hbound : ∀ᶠ i in l, u i ∈ Metric.closedBall (0 : HilbertDomain N) r)
    (hweak : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x))) :
    Tendsto (fun i => C (u i)) l (𝓝 (C x)) :=
  Auxiliary.HilbertCompactWeak20261016.compact_map_tendsto_of_weak C hC l u x r hbound hweak

end InitialGap.PrincipalCompactWeak20261016
