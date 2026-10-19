import FractionalDimension.SubdivisionHomology
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FractionalDimension.Subdivision
universe u
variable {X Q Z : Type u} [Fintype X] [Fintype Q] [Fintype Z]

/-- The actual finite CSS homology Euler formula, including all redundant
named check rows through their relation-kernel dimensions. -/
theorem finiteXQuotient_euler (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (horth : HX * HZ.transpose = 0) :
    Module.finrank F2 (finiteXQuotient HX HZ) + Fintype.card X + Fintype.card Z =
      Fintype.card Q + Module.finrank F2 (LinearMap.ker HX.transpose.mulVecLin) +
        Module.finrank F2 (LinearMap.ker HZ.transpose.mulVecLin) := by
  have hlin : HZ.mulVecLin.comp HX.transpose.mulVecLin = 0 := by
    rw [← Matrix.mulVecLin_mul, finite_transpose_orthogonal HX HZ horth, Matrix.mulVecLin_zero]
  have hle : LinearMap.range HX.transpose.mulVecLin ≤ LinearMap.ker HZ.mulVecLin :=
    LinearMap.range_le_ker_iff.mpr hlin
  have hB := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquot := ((LinearMap.range HX.transpose.mulVecLin).comap
    (LinearMap.ker HZ.mulVecLin).subtype).finrank_quotient_add_finrank
  rw [hB] at hquot
  change Module.finrank F2 (finiteXQuotient HX HZ) +
    Module.finrank F2 (LinearMap.range HX.transpose.mulVecLin) =
      Module.finrank F2 (LinearMap.ker HZ.mulVecLin) at hquot
  have hZ := LinearMap.finrank_range_add_finrank_ker HZ.mulVecLin
  have hXt := LinearMap.finrank_range_add_finrank_ker HX.transpose.mulVecLin
  have hZt := LinearMap.finrank_range_add_finrank_ker HZ.transpose.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card] at hZ hXt hZt
  have htranspose : Module.finrank F2 (LinearMap.range HZ.transpose.mulVecLin) =
      Module.finrank F2 (LinearMap.range HZ.mulVecLin) := Matrix.rank_transpose HZ
  omega

/-- Equal finite Euler characteristics and equal complete check-relation
kernel dimensions give equal actual CSS homology dimensions. -/
theorem finiteXQuotient_finrank_eq_of_euler
    {X' Q' Z' : Type u} [Fintype X'] [Fintype Q'] [Fintype Z']
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2)
    (HX' : Matrix X' Q' F2) (HZ' : Matrix Z' Q' F2)
    (horth : HX * HZ.transpose = 0) (horth' : HX' * HZ'.transpose = 0)
    (hEuler : (Fintype.card Q' : ℤ) - Fintype.card X' - Fintype.card Z' =
      (Fintype.card Q : ℤ) - Fintype.card X - Fintype.card Z)
    (hX : Module.finrank F2 (LinearMap.ker HX.transpose.mulVecLin) =
      Module.finrank F2 (LinearMap.ker HX'.transpose.mulVecLin))
    (hZ : Module.finrank F2 (LinearMap.ker HZ.transpose.mulVecLin) =
      Module.finrank F2 (LinearMap.ker HZ'.transpose.mulVecLin)) :
    Module.finrank F2 (finiteXQuotient HX HZ) = Module.finrank F2 (finiteXQuotient HX' HZ') := by
  have hseed := finiteXQuotient_euler HX HZ horth
  have hphysical := finiteXQuotient_euler HX' HZ' horth'
  omega

end FractionalDimension.Subdivision