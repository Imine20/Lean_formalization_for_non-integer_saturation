import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
open Set Metric Topology
namespace Auxiliary.QuotientCompact20261016

/-- Reconstruction from a norm-controlling compact observation. The reconstruction
is defined on the observation range; no compactness premise about the desired map
is hidden in this elementary functional-analytic step. -/
theorem compact_of_norm_control {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (C : ℝ) (hC : 0 ≤ C)
    (hAB : ∀ x, ‖A x‖ ≤ C * ‖B x‖) (hB : IsCompactOperator B) :
    IsCompactOperator A := by
  let R := LinearMap.range B.toLinearMap
  let pre : R → E := fun y => Classical.choose y.property
  have hpre (y : R) : B (pre y) = (y : G) := Classical.choose_spec y.property
  let reconstruct : R → F := fun y => A (pre y)
  have hrec (x : E) : reconstruct ⟨B x, ⟨x,rfl⟩⟩ = A x := by
    have hz : B (pre ⟨B x, ⟨x,rfl⟩⟩ - x) = 0 := by rw [map_sub, hpre, sub_self]
    have ha : A (pre ⟨B x, ⟨x,rfl⟩⟩ - x) = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa [hz] using hAB (pre ⟨B x, ⟨x,rfl⟩⟩ - x)) (norm_nonneg _))
    exact sub_eq_zero.mp (by simpa only [map_sub] using ha)
  have hLip : LipschitzWith ⟨C,hC⟩ reconstruct := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    change dist (reconstruct y) (reconstruct z) ≤ C * dist y z
    have ht := hAB (pre y - pre z)
    simp only [map_sub, hpre] at ht
    simpa only [reconstruct, Subtype.dist_eq, dist_eq_norm,
      ← Submodule.coe_sub, Submodule.norm_coe] using ht
  let S := B '' ball (0 : E) 1
  have hS : TotallyBounded S :=
    (hB.isCompact_closure_image_ball 1).totallyBounded.subset subset_closure
  have hSR : TotallyBounded ((Subtype.val : R → G) ⁻¹' S) :=
    totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing hS
  have him : reconstruct '' ((Subtype.val : R → G) ⁻¹' S) = A '' ball (0 : E) 1 := by
    ext y
    constructor
    · rintro ⟨z, ⟨x,hx,hxz⟩,rfl⟩
      have hz : z = ⟨B x, ⟨x,rfl⟩⟩ := Subtype.ext hxz.symm
      rw [hz,hrec]
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨B x,⟨x,rfl⟩⟩,⟨x,hx,rfl⟩,hrec x⟩
  apply (isCompactOperator_iff_isCompact_closure_image_ball A.toLinearMap zero_lt_one).mpr
  change IsCompact (closure (A '' ball (0 : E) 1))
  rw [← him]
  exact (hSR.image hLip.uniformContinuous).closure.isCompact_of_isClosed isClosed_closure

end Auxiliary.QuotientCompact20261016

namespace Auxiliary.QuotientCompact20261016
open Set Topology Filter
/-- A finite collection of actual compact observations is compact in the product norm. -/
theorem compact_pi {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (T : ∀ i, E →L[ℝ] F i) (hT : ∀ i, IsCompactOperator (T i)) :
    IsCompactOperator (ContinuousLinearMap.pi T) := by
  choose K hK hKT using hT
  refine ⟨Set.pi Set.univ K, isCompact_univ_pi hK, ?_⟩
  change ∀ᶠ x in 𝓝 (0 : E), (fun i => T i x) ∈ Set.pi Set.univ K
  have h : ∀ᶠ x in 𝓝 (0 : E), ∀ i, T i x ∈ K i := Filter.eventually_all.mpr hKT
  exact h.mono (fun x hx i _ => hx i)
end Auxiliary.QuotientCompact20261016
