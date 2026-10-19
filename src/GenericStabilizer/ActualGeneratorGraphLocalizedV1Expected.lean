import GenericStabilizer.ActualGeneratorGraphLocalizedV1

open CSSHilbert FractionalDimension GenericStabilizer
open scoped BigOperators
noncomputable section
universe u
variable {n : ℕ} (H : PhysicalPauliSubgroup n)

example {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    Submodule.span F2 (Set.range (fun i => H.label (g i))) = H.binaryCode.stabilizer :=
  H.generator_label_span g hgen

example (v : H.group) (q : Fin n) :
    operatorNonidentityAt (v : OperatorUnits n).val q ↔ nonidentityAt (H.label v) q :=
  H.operator_support_iff_label v q

example {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    Set.range (H.presentation g hgen).generator = Set.range (fun i => H.label (g i)) :=
  H.presentation_range g hgen

example {ι : Type u} (g : ι → H.group)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : OperatorUnits n))) = H.group) :
    (H.presentation g hgen).graph = physicalOperatorGraph (fun i => (g i : OperatorUnits n)) :=
  H.presentation_graph g hgen

example (hk : 0 < H.binaryCode.encodedQubits) :
    CoherentPauliLift.ordinaryDistance H.coherentLift = (H.physicalLogicalDistance hk : WithTop ℕ) ∧
      0 < H.physicalLogicalDistance hk ∧
      H.binaryCode.DistanceAtLeast (H.physicalLogicalDistance hk) :=
  H.physicalLogicalDistance_spec hk

example (hk : H.binaryCode.encodedQubits = 0) :
    (H.binaryCode.encodedQubits : ℝ) = 0 ∧
      Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) = 1 ∧
      CoherentPauliLift.ordinaryDistance H.coherentLift = ⊤ := H.zero_logical_boundary hk

example {ι : Type u} (g : ι → H.group)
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
          ((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1)*(n:ℝ)/(R:ℝ)^2 :=
  H.localized_parameter_bound g hgen hconn hk R hd1 hR beta cb Cb Cs
    hbeta hcb hCb hCs hlower hupper hsphere hsmall

#print axioms GenericStabilizer.PhysicalPauliSubgroup.generator_label_span
#print axioms GenericStabilizer.PhysicalPauliSubgroup.operator_support_iff_label
#print axioms GenericStabilizer.PhysicalPauliSubgroup.presentation_range
#print axioms GenericStabilizer.PhysicalPauliSubgroup.presentation_graph
#print axioms GenericStabilizer.PhysicalPauliSubgroup.physicalLogicalDistance_spec
#print axioms GenericStabilizer.PhysicalPauliSubgroup.localized_parameter_bound
#print axioms GenericStabilizer.PhysicalPauliSubgroup.zero_logical_boundary
end
