import Bridge.MatrixRank
import FractionalDimension.CSSHomology
namespace CSSHilbert
open FractionalDimension
noncomputable section
variable {n xChecks zChecks : ℕ}
variable (HX : Matrix (Fin xChecks) (Fin n) F2)
  (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)

/-- The quotient used by the Hilbert realization is the existing binary homology quotient. -/
def binaryQuotientEquiv : Cosets (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) ≃ₗ[F2]
    CSSHomology.XQuotient HX HZ := by
  have transport (C D : Submodule F2 (Bits n)) (e : C=D) :
      (C ⧸ (CSSDistance.rowSpace HX).comap C.subtype) ≃ₗ[F2]
      (D ⧸ (CSSDistance.rowSpace HX).comap D.subtype) := by
    subst D
    exact LinearEquiv.refl _ _
  exact transport _ _ (perp_rowSpace_eq_ker HZ)

include orth

theorem physicalDimension_eq_homology_card : Module.finrank ℂ (rowCode HX HZ) =
    Nat.card (CSSHomology.XQuotient HX HZ) := by
  have he := rowCode_eq_cosetCode (fun i j => HX i j) (fun i j => HZ i j)
  have hd := (physicalDimension _ _ (matrix_orthogonality HX HZ orth)).trans
    (Nat.card_congr (binaryQuotientEquiv HX HZ).toEquiv)
  exact (congrArg (fun W : Submodule ℂ (Hilbert n) => Module.finrank ℂ W) he).trans hd

theorem physicalDimension_eq_pow_homology : Module.finrank ℂ (rowCode HX HZ) =
    2 ^ Module.finrank F2 (CSSHomology.XQuotient HX HZ) := by
  rw [physicalDimension_eq_homology_card HX HZ orth, Module.natCard_eq_pow_finrank (K := F2)]
  simp [Nat.card_eq_fintype_card]

/-- Even the categorical homology object has the proved physical cardinality interpretation. -/
theorem physicalDimension_eq_categorical_homology_card :
    Module.finrank ℂ (rowCode HX HZ) = Nat.card (CSSHomology.xComplex HX HZ orth).homology := by
  rw [physicalDimension_eq_homology_card HX HZ orth]
  exact Nat.card_congr (CSSHomology.xHomologyEquiv HX HZ orth).symm.toEquiv
end
end CSSHilbert
