import OperationalErasure.NecessaryInformation
import OperationalErasure.DensitySpan

/-! States-only restoration is equivalent to all-supported-matrix restoration
for EVERY actual finite-Kraus erasure decoder of the SAME original CSS code. -/
namespace OperationalErasure
open CSSHilbert CSSErrorSectors CSSRecoveryCompletion ActualErasureTwirl
open scoped BigOperators
open scoped ComplexOrder
noncomputable section

/-- The literal computational partial trace is complex linear. -/
def actualPartialTraceLinearMap {n : ℕ} (R : Finset (Fin n)) :
    Matrix (Bits n) (Bits n) ℂ →ₗ[ℂ] Matrix (ActualErasureTwirl.Complement R) (ActualErasureTwirl.Complement R) ℂ where
  toFun := partialTrace R
  map_add' ρ σ := by
    ext v w
    simp only [partialTrace, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext v w
    simp only [partialTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- No canonical-recovery restriction: any finite rectangular Kraus family is
admitted. Actual projection self-adjointness and idempotence are internally
proved; neither completeness nor CP is needed for this linear equivalence. -/
theorem actual_finiteKraus_density_iff_all_supported {n : ℕ}
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    {κ : Type*} [Fintype κ] (K : κ → Matrix (Bits n) (ActualErasureTwirl.Complement R) ℂ) :
    (∀ ρ : Matrix (Bits n) (Bits n) ℂ,
      ρ.PosSemidef → Matrix.trace ρ = 1 →
      matrixEquiv (codeProjection CX CZ) * ρ * matrixEquiv (codeProjection CX CZ) = ρ →
      krausMap K (partialTrace R ρ) = ρ) ↔
    RecoversSupported R (matrixEquiv (codeProjection CX CZ)) (krausMap K) := by
  let Q := matrixEquiv (codeProjection CX CZ)
  have hself : Q.conjTranspose = Q := by
    simpa only [Q, matrixEquiv_star] using congrArg matrixEquiv (codeProjection_self CX CZ)
  have hid : Q * Q = Q := by
    simpa only [Q, matrixEquiv_mul] using congrArg matrixEquiv (codeProjection_sq CX CZ)
  let L := (krausLinearMap K).comp (actualPartialTraceLinearMap R)
  exact fixed_density_iff_fixed_supported Q hself hid L

end
end OperationalErasure
