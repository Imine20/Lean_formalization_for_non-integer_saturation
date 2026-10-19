import GenericStabilizer.PhysicalPauliExtractionV1

/-! SOURCE_NOT_COMPILED. Five exact handwritten types and five named targets.
No encoded-dimension, ordinary-distance or operational-recovery result is claimed. -/
namespace GenericStabilizer.PhysicalExpected
open CSSHilbert FractionalDimension
noncomputable section
variable {n : ℕ} (H : GenericStabilizer.PhysicalPauliSubgroup n)

example (u : H.group) (z : ℂ)
    (hu : (u : OperatorUnits n).val = z • (1 : Module.End ℂ (Hilbert n))) : u = 1 := by
  exact GenericStabilizer.PhysicalPauliSubgroup.scalar_eq_one H u z hu

example : Function.Injective H.label := by
  exact GenericStabilizer.PhysicalPauliSubgroup.label_injective H

example (u v : H.group) : symplectic (H.label u) (H.label v) = 0 := by
  exact GenericStabilizer.PhysicalPauliSubgroup.labels_isotropic H u v

example : Function.Surjective H.representative := by
  exact GenericStabilizer.PhysicalPauliSubgroup.representative_surjective H

example (f : Hilbert n) :
    f ∈ GenericStabilizer.CoherentPauliLift.codeSpace H.coherentLift ↔
      ∀ u : H.group, (u : OperatorUnits n).val f = f := by
  exact GenericStabilizer.PhysicalPauliSubgroup.coherent_fixed_iff H f

#print axioms GenericStabilizer.PhysicalPauliSubgroup.scalar_eq_one
#print axioms GenericStabilizer.PhysicalPauliSubgroup.label_injective
#print axioms GenericStabilizer.PhysicalPauliSubgroup.labels_isotropic
#print axioms GenericStabilizer.PhysicalPauliSubgroup.representative_surjective
#print axioms GenericStabilizer.PhysicalPauliSubgroup.coherent_fixed_iff
end
end GenericStabilizer.PhysicalExpected
