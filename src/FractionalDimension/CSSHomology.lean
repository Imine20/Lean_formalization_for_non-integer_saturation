import FractionalDimension.CSSDistance
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# CSS pure sectors as actual Mathlib homology quotients

The X-sector short complex is HX.transpose followed by HZ; the Z-sector
complex is HZ.transpose followed by HX. Orthogonality proves the square-zero
identity. The categorical homology is linearly equivalent to the explicit
kernel modulo the corresponding row space, with a nonzero-class logical test.
-/

open CategoryTheory

namespace FractionalDimension
namespace CSSHomology

variable {n xChecks zChecks : ℕ}

theorem transpose_orthogonal
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) : HZ * HX.transpose = 0 := by
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht

/-- The actual X-sector chain complex, using the standard homology API. -/
def xComplex
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) : ShortComplex (ModuleCat F2) :=
  ShortComplex.moduleCatMk HX.transpose.mulVecLin HZ.mulVecLin (by
    rw [← Matrix.mulVecLin_mul, transpose_orthogonal HX HZ h, Matrix.mulVecLin_zero])

/-- The Z-sector chain complex has the two check matrices exchanged. -/
def zComplex
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) : ShortComplex (ModuleCat F2) :=
  xComplex HZ HX (transpose_orthogonal HX HZ h)

theorem range_transpose_eq_rowSpace {checks : ℕ}
    (H : Matrix (Fin checks) (Fin n) F2) :
    LinearMap.range H.transpose.mulVecLin = CSSDistance.rowSpace H := by
  rw [Matrix.range_mulVecLin]
  rfl

/-- Boundaries inside the cycle space are exactly the row space restricted to cycles. -/
theorem xBoundaries_eq_rowSpace_comap
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    LinearMap.range (xComplex HX HZ h).moduleCatToCycles =
      (CSSDistance.rowSpace HX).comap (LinearMap.ker HZ.mulVecLin).subtype := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    change x.val ∈ CSSDistance.rowSpace HX
    rw [← range_transpose_eq_rowSpace]
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro hx
    change x.val ∈ CSSDistance.rowSpace HX at hx
    rw [← range_transpose_eq_rowSpace] at hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_⟩
    apply Subtype.ext
    exact hy

/-- The exact pure-X quotient, retaining the full named-row span. -/
abbrev XQuotient
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) :=
  LinearMap.ker HZ.mulVecLin ⧸
    (CSSDistance.rowSpace HX).comap (LinearMap.ker HZ.mulVecLin).subtype

abbrev ZQuotient
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) :=
  XQuotient HZ HX

/-- An actual linear equivalence from Mathlib categorical homology to the CSS quotient. -/
noncomputable def xHomologyEquiv
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    (xComplex HX HZ h).homology ≃ₗ[F2] XQuotient HX HZ :=
  (xComplex HX HZ h).moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (xBoundaries_eq_rowSpace_comap HX HZ h))

noncomputable def zHomologyEquiv
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) :
    (zComplex HX HZ h).homology ≃ₗ[F2] ZQuotient HX HZ :=
  xHomologyEquiv HZ HX (transpose_orthogonal HX HZ h)

/-- A cycle represents a nonzero X-sector class exactly when its Pauli is logical. -/
theorem logical_pureX_iff_nonzero_class
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) (x : LinearMap.ker HZ.mulVecLin) :
    (CSSMatrices.toBinaryStabilizer HX HZ h).Logical (x.val, 0) ↔
      (Submodule.Quotient.mk x : XQuotient HX HZ) ≠ 0 := by
  rw [CSSDistance.logical_pureX_iff]
  have hx : HZ.mulVec x.val = 0 := x.property
  simp only [hx, true_and, ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply]

/-- A cycle represents a nonzero Z-sector class exactly when its Pauli is logical. -/
theorem logical_pureZ_iff_nonzero_class
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (h : HX * HZ.transpose = 0) (z : LinearMap.ker HX.mulVecLin) :
    (CSSMatrices.toBinaryStabilizer HX HZ h).Logical (0, z.val) ↔
      (Submodule.Quotient.mk z : ZQuotient HX HZ) ≠ 0 := by
  rw [CSSDistance.logical_pureZ_iff]
  have hz : HX.mulVec z.val = 0 := z.property
  simp only [hz, true_and, ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply]

end CSSHomology
end FractionalDimension
