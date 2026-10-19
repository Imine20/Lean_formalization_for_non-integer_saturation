import FractionalDimension.EncodedDimension
import FractionalDimension.CSSHomology
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact encoded dimension of the actual CSS stabilizer and its pure sectors. -/
namespace FractionalDimension.CSSCodeDimension

variable {n xChecks zChecks : ℕ}

/-- The product submodule is linearly the product of the actual row spaces. -/
def rowProductEquiv
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) :
    (CSSDistance.rowSpace HX).prod (CSSDistance.rowSpace HZ) ≃ₗ[F2]
      CSSDistance.rowSpace HX × CSSDistance.rowSpace HZ where
  toFun p := (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact rank, retaining every named row and allowing arbitrary dependencies. -/
theorem stabilizer_finrank
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    Module.finrank F2 (CSSMatrices.toBinaryStabilizer HX HZ h).stabilizer =
      Module.finrank F2 (CSSDistance.rowSpace HX) +
      Module.finrank F2 (CSSDistance.rowSpace HZ) := by
  rw [CSSDistance.stabilizer_eq_prod_rowSpaces HX HZ h,
    (rowProductEquiv HX HZ).finrank_eq, Module.finrank_prod]

/-- Row rank equals the rank of the actual matrix contraction. -/
theorem rowSpace_finrank {checks : ℕ} (H : Matrix (Fin checks) (Fin n) F2) :
    Module.finrank F2 (CSSDistance.rowSpace H) =
      Module.finrank F2 (LinearMap.range H.mulVecLin) := by
  exact H.rank_eq_finrank_span_row.symm

/-- CSS orthogonality places the entire X boundary space inside the Z kernel. -/
theorem rowSpace_le_ker
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    CSSDistance.rowSpace HX ≤ LinearMap.ker HZ.mulVecLin := by
  rw [← CSSHomology.range_transpose_eq_rowSpace]
  rintro _ ⟨v, rfl⟩
  change HZ.mulVecLin (HX.transpose.mulVecLin v) = 0
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
    CSSHomology.transpose_orthogonal HX HZ h, Matrix.mulVecLin_zero]
  rfl

/-- Rank-nullity for the exact kernel modulo its full X row boundaries. -/
theorem xQuotient_finrank_add_rows
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    Module.finrank F2 (CSSHomology.XQuotient HX HZ) +
      Module.finrank F2 (CSSDistance.rowSpace HX) +
      Module.finrank F2 (CSSDistance.rowSpace HZ) = n := by
  have hb := (Submodule.comapSubtypeEquivOfLe (rowSpace_le_ker HX HZ h)).finrank_eq
  have hq := ((CSSDistance.rowSpace HX).comap
    (LinearMap.ker HZ.mulVecLin).subtype).finrank_quotient_add_finrank
  have hk := HZ.mulVecLin.finrank_range_add_finrank_ker
  rw [hb] at hq
  rw [← rowSpace_finrank HZ] at hk
  have hn : Module.finrank F2 (Fin n → F2) = n := by simp
  rw [hn] at hk
  change Module.finrank F2 (CSSHomology.XQuotient HX HZ) + _ = _ at hq
  omega

/-- Encoded qubits of the genuine CSS code equal the actual pure-X homology dimension. -/
theorem encodedQubits_eq_xQuotient_finrank
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    (CSSMatrices.toBinaryStabilizer HX HZ h).encodedQubits =
      Module.finrank F2 (CSSHomology.XQuotient HX HZ) := by
  have hs := stabilizer_finrank HX HZ h
  have hq := xQuotient_finrank_add_rows HX HZ h
  unfold BinaryStabilizer.encodedQubits
  omega

/-- The dual sector has the same encoded dimension, with no row independence premise. -/
theorem encodedQubits_eq_zQuotient_finrank
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    (CSSMatrices.toBinaryStabilizer HX HZ h).encodedQubits =
      Module.finrank F2 (CSSHomology.ZQuotient HX HZ) := by
  have hs := stabilizer_finrank HX HZ h
  have hq := xQuotient_finrank_add_rows HZ HX (CSSHomology.transpose_orthogonal HX HZ h)
  unfold BinaryStabilizer.encodedQubits
  change _ = Module.finrank F2 (CSSHomology.XQuotient HZ HX)
  omega

end FractionalDimension.CSSCodeDimension
