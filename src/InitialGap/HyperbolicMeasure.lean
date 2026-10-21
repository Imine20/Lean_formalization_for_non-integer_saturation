import InitialGap.ActionCoordinates
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Measure

open MeasureTheory
namespace InitialGap
noncomputable section

/-- Hyperbolic area in real coordinates, extended by zero below the real axis. -/
def verticalWeight (y : ℝ) : ℝ := if 0 < y then 1/y^2 else 0

def hyperbolicArea : Measure (ℝ × ℝ) :=
  volume.prod (volume.withDensity (fun y => ENNReal.ofReal (verticalWeight y)))

theorem verticalWeight_measurable : Measurable verticalWeight := by
  unfold verticalWeight
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.div (measurable_id.pow_const 2)) measurable_const

/-- This really is the density dx dy/y² on y>0. -/
theorem hyperbolicArea_density : hyperbolicArea =
    (volume.prod volume).withDensity
      (fun z : ℝ × ℝ => ENNReal.ofReal (if 0 < z.2 then 1/z.2^2 else 0)) := by
  unfold hyperbolicArea
  exact prod_withDensity_right (verticalWeight_measurable.ennreal_ofReal)

/-- Actual horizontal translations preserve hyperbolic area, at measure level. -/
theorem horizontal_area_preserving (a : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1+a,z.2)) hyperbolicArea hyperbolicArea := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).prod
    (MeasurePreserving.id (volume.withDensity (fun y => ENNReal.ofReal (verticalWeight y))))
  convert h using 1 <;> first
    | rfl
    | (funext z; exact Prod.ext (add_comm _ _) rfl)
end
end InitialGap

namespace InitialGap
noncomputable section
open UpperHalfPlane
open scoped MatrixGroups
/-- The rational coordinate map agrees with the actual action above the axis. -/
def coordinateAction (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (horizontalImage (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 z.2,
    transformedHeight (g 1 0) (g 1 1) z.1 z.2)

theorem coordinateAction_actual (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    coordinateAction g (z.re,z.im) = ((g • z).re,(g • z).im) := by
  rw [actual_re, actual_im]
  rfl

theorem upper_coordinateAction (N : ℕ) (z : ℝ × ℝ) :
    coordinateAction (upper N) z = (z.1+N,z.2) := by
  simp [coordinateAction, upper, horizontalImage, denominatorSq, transformedHeight]

theorem upper_area_preserving (N : ℕ) :
    MeasurePreserving (coordinateAction (upper N)) hyperbolicArea hyperbolicArea := by
  have he : coordinateAction (upper N) = (fun z : ℝ × ℝ => (z.1+N,z.2)) :=
    funext (upper_coordinateAction N)
  rw [he]
  exact horizontal_area_preserving N
end
end InitialGap
