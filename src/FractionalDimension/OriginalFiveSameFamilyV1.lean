import GraphInterpolation.ConcreteSchreierFiveGapV1
import FractionalDimension.SameFamilyQuantum
import FractionalDimension.SameFamilyFullLDPC

/-!
# One original-Gamma quantum family, with internally obtained ambient gap

SOURCE_NOT_COMPILED. One call to the existing quantum-family theorem selects
R,D,W,a,b,inverse maps and the actual code/matrix/native-presentation family ONCE.
The actual original five integral occurrences supply the uniform gap internally.
The full-range pure LDPC witness is appended to THAT SAME joint conclusion.

ConstructionInputs is the complete coding/covering record, not merely a distance
certificate. Its displayed ceiling is a certified LOWER distance sequence.
JointConclusions.parameters instead uses the actual ordinary mixed-Pauli distance
and its Theta/saturation bounds. The actual Hilbert-space dimension and quantum
distance are identified with those SAME matrices. Every operator presentation in
the chosen arbitrary index universe remains unrestricted, including infinite
repetition, mixed/high-weight/nonlocal rows and unbounded presentation degree.
Geometry and localization use the SAME native P, without identifying it with
ConstructionInputs.specified. No native/full-proof/whole-manuscript acceptance
is claimed by this source-only assembly.
-/

namespace FractionalDimension.OriginalFiveSameFamilyV1
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerPhysicalPlacement ActualParameterScales CSSHilbert
open SameFamilyMain SameFamilyQuantum SameFamilyFullLDPC
open GraphInterpolation.ConcreteSchreierFiveGapV1
open scoped Classical
noncomputable section
universe u

/-- All displayed fields are conclusions for ONE actual original-Gamma family. -/
theorem exists_same_original_quantum_family {beta : ℝ} (hb : 2 < beta) :
    ∃ (R : Recipe beta) (D : ℕ) (W : Witness D),
    ∃ a b : (m : ℕ) → Fin (1024 * D) → IntegralSheet R.ell (R.S m),
    ∃ invI invJ : Fin (1024 * D) ≃ Fin (1024 * D),
      let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let M := ActualOperatorMinimum.actualMatrixFamily R.S R.ell a b invI invJ
        W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
      let P := ActualLocalizedPhysicalScale.nativePresentation hb R D W a b invI invJ
      M.toStabilizerFamily = C ∧
      ∃ density : ℝ, 0 < density ∧ ∃ construction : ConstructionInputs C beta,
        construction.distance = (fun m =>
          ⌈density * (Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ) * ((R.S m).length : ℝ)⌉₊) ∧
        JointConclusions.{u} M P beta construction (fun m => (R.S m).length) ∧
        QuantumInterpretation M construction.has_logical ∧
        (∀ m, NativeCSSPurity.PurePresentation (P m).presentation) ∧
        FullLDPCValueRangeWitness C P := by
  obtain ⟨g, hg, ambient⟩ := exists_original_uniform_schreier_gap
  obtain ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction, hformula, joint, quantum⟩ :=
    SameFamilyQuantum.exists_same_family_quantum.{u} hb
      originalIntegralAlphabet originalInverse originalInverse_involutive originalIntegralAlphabet_inverse
      g hg ambient
  refine ⟨R, D, W, a, b, invI, invJ, hcode, density, hdensity, construction, hformula, ?_⟩
  exact SameFamilyFullLDPC.quantum_family_full_ldpc_of_joint.{u}
    hb R D W a b invI invJ construction joint quantum

end
end FractionalDimension.OriginalFiveSameFamilyV1
