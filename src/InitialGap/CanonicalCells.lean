import InitialGap.PrincipalBundle

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace InitialGap.CanonicalUnfolding20261016
open AnalyticDensity20261016
noncomputable section

/-- Interior cell overlap is exactly the ineffective centre, not just equality of points. -/
theorem interior_matrix_unique {z : ℍ} {g : IntegralGroup}
    (hz : z ∈ ModularGroup.fdo) (hg : g • z ∈ ModularGroup.fdo) :
    g = 1 ∨ g = -1 := by
  exact ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hg

lemma modularInterior_measurable : MeasurableSet ModularGroup.fdo :=
  ((isOpen_lt continuous_const
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
    (isOpen_lt UpperHalfPlane.continuous_re.abs continuous_const)).measurableSet

lemma minus_one_action (z : ℍ) : (-1 : IntegralGroup) • z = z := by
  rw [ModularGroup.SL_neg_smul, one_smul]

end
end InitialGap.CanonicalUnfolding20261016
