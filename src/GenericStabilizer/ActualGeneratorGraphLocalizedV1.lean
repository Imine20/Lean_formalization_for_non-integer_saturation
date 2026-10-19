import GenericStabilizer.PauliCompressionDistanceV1
import FractionalDimension.CSSPhysicalPresentations
import FractionalDimension.LocalizedParameter
import Mathlib.Algebra.Group.Subgroup.Map

/-!
SOURCE_NOT_COMPILED. Arbitrary actual-H generators retain their entire binary
span, full finite value set and exact operator common-support graph. The index
universe is unrestricted; no cardinality, weight, degree, independence or
locality constraint is imposed. Positive-k distance is the attained actual
nonscalar Pauli minimum. Zero-k has WithTop distance top, never paper Nat zero.
-/
namespace GenericStabilizer.PhysicalPauliSubgroup
open CSSHilbert FractionalDimension
open scoped BigOperators
noncomputable section
universe u
variable {n : ℕ} (H : PhysicalPauliSubgroup n)

/-- Ambient subgroup generation, with every supplied occurrence retained. -/
theorem generator_label_span {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    Submodule.span F2 (Set.range (fun i => H.label (g i))) = H.binaryCode.stabilizer := by
  let W := Submodule.span F2 (Set.range (fun i => H.label (g i)))
  let K : Subgroup H.group := {
    carrier := {v | H.label v ∈ W}
    one_mem' := by
      change H.label 1 ∈ W
      rw [H.label_one]
      exact W.zero_mem
    mul_mem' := by
      intro a b ha hb
      change H.label (a*b) ∈ W
      rw [H.label_mul]
      exact W.add_mem ha hb
    inv_mem' := by
      intro a ha
      change H.label a⁻¹ ∈ W
      rw [H.label_inv]
      exact W.neg_mem ha }
  have hclosure : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) ≤
      K.map H.group.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro v ⟨i, rfl⟩
    exact ⟨g i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  have hall (v : H.group) : H.label v ∈ W := by
    have hv : (v : OperatorUnits n) ∈ K.map H.group.subtype :=
      hclosure (by rw [hgen]; exact v.property)
    obtain ⟨w, hw, he⟩ := hv
    have hwe : w = v := Subtype.ext he
    exact hwe ▸ hw
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    exact ⟨g i, rfl⟩
  · rintro p ⟨v, rfl⟩
    exact hall v

/-- The true operator support, including the derived non-real Pauli phase. -/
theorem operator_support_iff_label (v : H.group) (q : Fin n) :
    operatorNonidentityAt (v : OperatorUnits n).val q ↔ nonidentityAt (H.label v) q := by
  obtain ⟨k, hk⟩ := H.label_phased v
  rw [hk, phase_support_invariant _ (phase_ne_zero k), operator_support_exact]

/-- Compression uses all distinct label VALUES, not an independent basis. -/
def presentation {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    GeneratingPresentation H.binaryCode :=
  GeneratingPresentation.ofIndexed (fun i => H.label (g i)) (H.generator_label_span g hgen)

theorem presentation_range {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    Set.range (H.presentation g hgen).generator = Set.range (fun i => H.label (g i)) :=
  GeneratingPresentation.ofIndexed_range _ _

/-- Equality is of the ENTIRE raw operator clique graph, in both directions. -/
theorem presentation_graph {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    (H.presentation g hgen).graph = physicalOperatorGraph (fun i => (g i : OperatorUnits n)) := by
  change (GeneratingPresentation.ofIndexed _ _).graph = _
  rw [GeneratingPresentation.ofIndexed_graph_eq]
  ext q r
  change (q ≠ r ∧ ∃ i, nonidentityAt (H.label (g i)) q ∧ nonidentityAt (H.label (g i)) r) ↔
    (q ≠ r ∧ ∃ i, operatorNonidentityAt (g i : OperatorUnits n).val q ∧
      operatorNonidentityAt (g i : OperatorUnits n).val r)
  simp only [H.operator_support_iff_label]

/-- Defined only for positive logical-qubit count, from the attained physical minimum. -/
def physicalLogicalDistance (hk : 0 < H.binaryCode.encodedQubits) : ℕ :=
  pauliWeight (CoherentPauliLift.ordinaryDistance_attained_of_encodedQubits_pos
    H.coherentLift hk).choose

/-- The chosen integer is exactly actual nonscalar-compression distance and a binary lower bound. -/
theorem physicalLogicalDistance_spec (hk : 0 < H.binaryCode.encodedQubits) :
    CoherentPauliLift.ordinaryDistance H.coherentLift = (H.physicalLogicalDistance hk : WithTop ℕ) ∧
      0 < H.physicalLogicalDistance hk ∧
      H.binaryCode.DistanceAtLeast (H.physicalLogicalDistance hk) := by
  have hs := (CoherentPauliLift.ordinaryDistance_attained_of_encodedQubits_pos
    H.coherentLift hk).choose_spec
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- The localized paper hypotheses apply on the SAME actual-H graph/code/distance.
The number k is the derived physical log-dimension: finrank(code H)=2^k. -/
theorem localized_parameter_bound {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group)
    (hconn : (physicalOperatorGraph (fun i => (g i : OperatorUnits n))).Connected)
    (hk : 0 < H.binaryCode.encodedQubits) (R : ℕ)
    (hd1 : 1 < H.physicalLogicalDistance hk) (hR : 6 ≤ R)
    (beta cb Cb Cs : ℝ) (hbeta : 1 < beta)
    (hcb : 0 < cb) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      cb*(t:ℝ)^beta ≤ ((LocalizedBound.ball
        (physicalOperatorGraph (fun i => (g i : OperatorUnits n))) q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((LocalizedBound.ball (physicalOperatorGraph (fun i => (g i : OperatorUnits n)))
        q t).card : ℝ) ≤ Cb*(t:ℝ)^beta)
    (hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((LocalizedBound.sphere (physicalOperatorGraph (fun i => (g i : OperatorUnits n)))
        q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1))
    (hsmall : Cs*(2*(R:ℝ))^(beta-1) < (H.physicalLogicalDistance hk : ℝ)) :
    Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) =
        2 ^ H.binaryCode.encodedQubits ∧
      (H.binaryCode.encodedQubits : ℝ) ≤
        3*(⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)*
          ((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1)*(n:ℝ)/(R:ℝ)^2 := by
  refine ⟨H.physical_dimension_pow, ?_⟩
  apply LocalizedBound.localized_parameter_bound (H.presentation g hgen)
    (by simpa only [H.presentation_graph g hgen] using hconn)
    (H.physicalLogicalDistance hk) R (H.physicalLogicalDistance_spec hk).2.2
    hd1 hR beta cb Cb Cs hbeta hcb hCb hCs
  · simpa only [H.presentation_graph g hgen] using hlower
  · simpa only [H.presentation_graph g hgen] using hupper
  · simpa only [H.presentation_graph g hgen] using hsphere
  · exact hsmall

/-- k=0 is directly trivial; its physical distance remains top, also when n=0. -/
theorem zero_logical_boundary (hk : H.binaryCode.encodedQubits = 0) :
    (H.binaryCode.encodedQubits : ℝ) = 0 ∧
      Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) = 1 ∧
      CoherentPauliLift.ordinaryDistance H.coherentLift = ⊤ := by
  refine ⟨by simp only [hk, Nat.cast_zero], ?_, ?_⟩
  · simpa only [hk, pow_zero] using H.physical_dimension_pow
  · exact (CoherentPauliLift.ordinaryDistance_eq_top_iff_encodedQubits_zero
      H.coherentLift).mpr hk

end
end GenericStabilizer.PhysicalPauliSubgroup
