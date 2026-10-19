import GenericStabilizer.ActualAmbientGeneratorsV1

open CSSHilbert FractionalDimension GenericStabilizer
open scoped BigOperators
noncomputable section
universe u
variable {n : ℕ} (H : PhysicalPauliSubgroup n)

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) (i : ι) : g i ∈ H.group :=
  H.ambient_generator_mem g hgen i

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) (i : ι) :
    (H.liftedGenerator g hgen i : OperatorUnits n) = g i := H.liftedGenerator_coe g hgen i

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Set.range (fun i => (H.liftedGenerator g hgen i : OperatorUnits n)) = Set.range g :=
  H.liftedGenerator_range g hgen

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Subgroup.closure (Set.range (fun i => (H.liftedGenerator g hgen i : OperatorUnits n))) =
      H.group := H.liftedGenerator_generates g hgen

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Submodule.span F2 (Set.range (fun i => H.label (H.liftedGenerator g hgen i))) =
      H.binaryCode.stabilizer := H.ambient_generator_label_span g hgen

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    Set.range (H.ambientPresentation g hgen).generator =
      Set.range (fun i => H.label (H.liftedGenerator g hgen i)) := H.ambientPresentation_range g hgen

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    physicalOperatorGraph (fun i => (H.liftedGenerator g hgen i : OperatorUnits n)) =
      physicalOperatorGraph g := H.liftedGenerator_graph g hgen

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group) :
    (H.ambientPresentation g hgen).graph = physicalOperatorGraph g := H.ambientPresentation_graph g hgen

example {ι : Type u} (g : ι → OperatorUnits n)
    (hgen : Subgroup.closure (Set.range g) = H.group)
    (hconn : (physicalOperatorGraph g).Connected)
    (hk : 0 < H.binaryCode.encodedQubits) (R : ℕ)
    (hd1 : 1 < H.physicalLogicalDistance hk) (hR : 6 ≤ R)
    (beta cb Cb Cs : ℝ) (hbeta : 1 < beta)
    (hcb : 0 < cb) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      cb*(t:ℝ)^beta ≤ ((LocalizedBound.ball (physicalOperatorGraph g) q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((LocalizedBound.ball (physicalOperatorGraph g) q t).card : ℝ) ≤ Cb*(t:ℝ)^beta)
    (hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((LocalizedBound.sphere (physicalOperatorGraph g) q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1))
    (hsmall : Cs*(2*(R:ℝ))^(beta-1) < (H.physicalLogicalDistance hk : ℝ)) :
    Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) =
        2 ^ H.binaryCode.encodedQubits ∧
      (H.binaryCode.encodedQubits : ℝ) ≤
        3*(⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)*
          ((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1)*(n:ℝ)/(R:ℝ)^2 :=
  H.ambient_localized_parameter_bound g hgen hconn hk R hd1 hR beta cb Cb Cs
    hbeta hcb hCb hCs hlower hupper hsphere hsmall

example (hk : H.binaryCode.encodedQubits = 0) :
    (H.binaryCode.encodedQubits : ℝ) = 0 ∧
      Module.finrank ℂ (CoherentPauliLift.codeSpace H.coherentLift) = 1 ∧
      CoherentPauliLift.ordinaryDistance H.coherentLift = ⊤ := H.zero_logical_boundary hk

example (H0 : PhysicalPauliSubgroup 0) :
    Module.finrank ℂ (CoherentPauliLift.codeSpace H0.coherentLift) = 1 ∧
      CoherentPauliLift.ordinaryDistance H0.coherentLift = ⊤ :=
  (H0.zero_logical_boundary (Nat.eq_zero_of_le_zero H0.binaryCode.encodedQubits_le)).2

#print axioms GenericStabilizer.PhysicalPauliSubgroup.ambient_generator_mem
#print axioms GenericStabilizer.PhysicalPauliSubgroup.liftedGenerator_coe
#print axioms GenericStabilizer.PhysicalPauliSubgroup.liftedGenerator_range
#print axioms GenericStabilizer.PhysicalPauliSubgroup.liftedGenerator_generates
#print axioms GenericStabilizer.PhysicalPauliSubgroup.ambient_generator_label_span
#print axioms GenericStabilizer.PhysicalPauliSubgroup.ambientPresentation_range
#print axioms GenericStabilizer.PhysicalPauliSubgroup.liftedGenerator_graph
#print axioms GenericStabilizer.PhysicalPauliSubgroup.ambientPresentation_graph
#print axioms GenericStabilizer.PhysicalPauliSubgroup.ambient_localized_parameter_bound
end
