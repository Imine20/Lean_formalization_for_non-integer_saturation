import FractionalDimension.AssouadSeparatorProof
import FractionalDimension.BGKLDistance
import FractionalDimension.Minimum

/-!
Both formerly external theorem records are now inhabited by proved theorems.
The remaining concrete construction witness is still explicit in the reduction.
-/
namespace FractionalDimension

theorem externalInputs_proved : ExternalInputs :=
  ⟨AssouadSeparatorProof.assouad_separator_input_proof, bgklDistanceInput_proved⟩

theorem minimumIntrinsicDimension_eq_without_external_inputs
    {C : StabilizerFamily} {beta : ℝ} (construction : ConstructionInputs C beta) :
    minimumIntrinsicDimension C = (beta : EReal) :=
  minimumIntrinsicDimension_eq externalInputs_proved construction

theorem minimumIntrinsicDimension_eq_and_attained_without_external_inputs
    {C : StabilizerFamily} {beta : ℝ} (construction : ConstructionInputs C beta) :
    minimumIntrinsicDimension C = (beta : EReal) ∧
      ∃ P : PresentationFamily C, AssouadDim C.n (presentationGraphs P) = (beta : EReal) :=
  minimumIntrinsicDimension_eq_and_attained externalInputs_proved construction

end FractionalDimension