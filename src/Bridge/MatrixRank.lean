import Bridge.BinaryModel
import Mathlib.LinearAlgebra.Matrix.Rank
namespace CSSHilbert
open FractionalDimension
variable {n xChecks zChecks : ℕ}

theorem perp_rowSpace_eq_ker {checks} (H : Matrix (Fin checks) (Fin n) F2) :
    perp (CSSDistance.rowSpace H) = LinearMap.ker H.mulVecLin := by
  ext x
  constructor
  · intro hx
    change H.mulVec x = 0
    funext i
    have hi := hx (H i) (Submodule.subset_span ⟨i,rfl⟩)
    exact hi
  · intro hx
    change H.mulVec x = 0 at hx
    have hh : CSSDistance.rowSpace H ≤ LinearMap.ker (pairing n x) := by
      apply Submodule.span_le.mpr
      rintro y ⟨i,rfl⟩
      change dot x (H i) = 0
      rw [dot_comm]
      exact congrFun hx i
    intro b hb
    exact (dot_comm b x).trans (hh hb)

theorem matrix_physicalDimension_rank
    (HX : Matrix (Fin xChecks) (Fin n) F2)
    (HZ : Matrix (Fin zChecks) (Fin n) F2) (h : HX * HZ.transpose = 0) :
    Module.finrank ℂ (rowCode HX HZ) = 2 ^ (n - HX.rank - HZ.rank) := by
  rw [matrix_physicalDimension HX HZ h]
  have hx : HX.rank = Module.finrank F2 (CSSDistance.rowSpace HX) := HX.rank_eq_finrank_span_row
  have hz : HZ.rank = Module.finrank F2 (CSSDistance.rowSpace HZ) := HZ.rank_eq_finrank_span_row
  rw [hx,hz]
  congr 1
  omega
end CSSHilbert
