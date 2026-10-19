import Bridge.MatrixRank
import Bridge.Distance
import Bridge.NormalizedBasis
namespace CSSHilbert
open FractionalDimension

/-- No qubits and no checks still gives a one-dimensional physical code. -/
example : Module.finrank ℂ
    (rowCode (0 : Matrix (Fin 0) (Fin 0) F2) (0 : Matrix (Fin 0) (Fin 0) F2)) = 1 := by
  rw [matrix_physicalDimension_rank _ _ (by simp)]
  simp

/-- Arbitrarily many zero checks impose no spurious dimension loss. -/
example (n x z : ℕ) : Module.finrank ℂ
    (rowCode (0 : Matrix (Fin x) (Fin n) F2) (0 : Matrix (Fin z) (Fin n) F2)) = 2^n := by
  rw [matrix_physicalDimension_rank _ _ (by simp)]
  simp
end CSSHilbert
