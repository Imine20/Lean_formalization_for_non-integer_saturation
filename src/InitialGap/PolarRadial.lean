import InitialGap.PolarCoordinates
import InitialGap.RadialGeometry

noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane PositiveKernel20261016 RadialRows20261016

/-- The actual point-pair parameter along the geodesic polar chart. -/
theorem polarPoint_pointPair (t θ : ℝ) :
    pointPair I (polarPoint t θ) = (cosh t - 1) / 2 := by
  rw [pointPair, complex_dist_sq]
  simp only [I_re, I_im, polarPoint_re, polarPoint_im]
  have hd := (polarDenom_pos t θ).ne'
  have hh := cosh_sq_sub_sinh_sq t
  have ht := sin_sq_add_cos_sq θ
  have hm : sinh t ^ 2 * (sin θ ^ 2 + cos θ ^ 2 - 1) = 0 := by
    rw [ht]; ring
  unfold polarX polarY polarDenom
  field_simp [show cosh t - sinh t * cos θ ≠ 0 from hd]
  nlinarith

end InitialGap.SphericalMultiplier20261016
