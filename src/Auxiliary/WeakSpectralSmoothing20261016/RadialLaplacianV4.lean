import Auxiliary.WeakSpectralSmoothing20261016.SmoothRowsV6
import InitialGap.HeightLaplacian

set_option maxHeartbeats 1000000
noncomputable section
open UpperHalfPlane Filter Topology MeasureTheory
open scoped ContDiff
namespace Auxiliary.WeakSpectralSmoothing20261016
open InitialGap.SphericalMultiplier20261016 InitialGap.PositiveKernel20261016
open InitialGap.AnalyticDensity20261016 InitialGap.RadialRows20261016

def radialArgument (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((p.1-a)^2 + (p.2-b)^2) / (4*b*p.2)

lemma radialArgument_dx (a b y x : ℝ) :
    HasDerivAt (fun x => radialArgument a b (x,y)) ((x-a)/(2*b*y)) x := by
  convert ((((hasDerivAt_id x).sub_const a).pow 2).add_const ((y-b)^2)).div_const (4*b*y) using 1 <;>
    dsimp [radialArgument] <;> ring

lemma radialArgument_dxx (a b y x : ℝ) :
    HasDerivAt (fun x => (x-a)/(2*b*y)) (1/(2*b*y)) x := by
  simpa using ((hasDerivAt_id x).sub_const a).div_const (2*b*y)

lemma radialArgument_dy (a b x y : ℝ) (hb : b ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun y => radialArgument a b (x,y))
      ((y^2-(x-a)^2-b^2)/(4*b*y^2)) y := by
  have h := (((hasDerivAt_id y).sub_const b).pow 2).const_add ((x-a)^2)
  have hd := (hasDerivAt_id y).const_mul (4*b)
  convert h.div hd (by exact mul_ne_zero (mul_ne_zero (by norm_num) hb) hy : 4*b*y ≠ 0) using 1 <;>
    (try funext t) <;> dsimp [radialArgument] <;> field_simp <;> ring

lemma radialArgument_dyy (a b x y : ℝ) (hb : b ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun y => (y^2-(x-a)^2-b^2)/(4*b*y^2))
      (((x-a)^2+b^2)/(2*b*y^3)) y := by
  have hn := (((hasDerivAt_id y).pow 2).sub_const ((x-a)^2)).sub_const (b^2)
  have hd := ((hasDerivAt_id y).pow 2).const_mul (4*b)
  convert hn.div hd (by exact mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero _ hy) : 4*b*y^2 ≠ 0) using 1 <;>
    (try funext t) <;> simp only [Pi.pow_apply, Pi.div_apply, id_eq] <;> field_simp <;> ring

lemma radial_profile_partialXX {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a b : ℝ) (p : ℝ × ℝ) :
    partialXX (fun p => φ (radialArgument a b p)) p =
      deriv (deriv φ) (radialArgument a b p) * ((p.1-a)/(2*b*p.2))^2 +
      deriv φ (radialArgument a b p) * (1/(2*b*p.2)) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφdd : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have he : deriv (fun x => φ (radialArgument a b (x,p.2))) =
      fun x => deriv φ (radialArgument a b (x,p.2)) * ((x-a)/(2*b*p.2)) := by
    funext x
    exact ((hφd _).hasDerivAt.comp x (radialArgument_dx a b p.2 x)).deriv
  change deriv (deriv (fun x => φ (radialArgument a b (x,p.2)))) p.1 = _
  rw [he]
  have hh := (((hφdd _).hasDerivAt.comp p.1 (radialArgument_dx a b p.2 p.1)).mul
    (radialArgument_dxx a b p.2 p.1)).deriv
  change deriv (fun x => deriv φ (radialArgument a b (x,p.2)) *
    ((x-a)/(2*b*p.2))) p.1 = _ at hh
  simpa only [Function.comp_apply, Prod.eta, pow_two, mul_assoc] using hh

lemma radial_profile_partialYY {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    partialYY (fun p => φ (radialArgument a b p)) p =
      deriv (deriv φ) (radialArgument a b p) *
        ((p.2^2-(p.1-a)^2-b^2)/(4*b*p.2^2))^2 +
      deriv φ (radialArgument a b p) * (((p.1-a)^2+b^2)/(2*b*p.2^3)) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφdd : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have he : deriv (fun y => φ (radialArgument a b (p.1,y))) =ᶠ[𝓝 p.2]
      fun y => deriv φ (radialArgument a b (p.1,y)) *
        ((y^2-(p.1-a)^2-b^2)/(4*b*y^2)) := by
    filter_upwards [eventually_ne_nhds hy] with y hy'
    exact ((hφd _).hasDerivAt.comp y (radialArgument_dy a b p.1 y hb hy')).deriv
  change deriv (deriv (fun y => φ (radialArgument a b (p.1,y)))) p.2 = _
  rw [he.deriv_eq]
  have hh := (((hφdd _).hasDerivAt.comp p.2 (radialArgument_dy a b p.1 p.2 hb hy)).mul
    (radialArgument_dyy a b p.1 p.2 hb hy)).deriv
  change deriv (fun y => deriv φ (radialArgument a b (p.1,y)) *
    ((y^2-(p.1-a)^2-b^2)/(4*b*y^2))) p.2 = _ at hh
  simpa only [Function.comp_apply, Prod.eta, pow_two, mul_assoc] using hh

lemma radialArgument_actual (z w : ℍ) :
    radialArgument w.re w.im (z.re,z.im) = pointPair z w := by
  simp only [radialArgument,pointPair,complex_dist_sq]
  congr 1 <;> ring

/-- The genuine radial differential identity, including the diagonal. -/
lemma radial_profile_laplacian {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z w : ℍ) :
    hyperbolicLaplacian (fun p => φ (radialArgument w.re w.im p)) z =
      -(pointPair z w * (pointPair z w + 1) * deriv (deriv φ) (pointPair z w) +
        (2*pointPair z w+1)*deriv φ (pointPair z w)) := by
  unfold hyperbolicLaplacian
  rw [radial_profile_partialXX hφ, radial_profile_partialYY hφ _ _
    (ne_of_gt w.im_pos) _ (ne_of_gt z.im_pos), ← radialArgument_actual z w]
  dsimp only [radialArgument]
  field_simp [ne_of_gt z.im_pos, ne_of_gt w.im_pos]
  <;> ring

/-- Bilateral equality is derived from the radial differential identity, not symmetry alone. -/
lemma radial_profile_bilateral {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z w : ℍ) :
    hyperbolicLaplacian (fun p => φ (radialArgument w.re w.im p)) z =
    hyperbolicLaplacian (fun p => φ (radialArgument z.re z.im p)) w := by
  rw [radial_profile_laplacian hφ, radial_profile_laplacian hφ, pointPair_symm z w]

def normalizedRadialProfile (R : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (1-t/R) / (∫ w, smoothSeed R I w ∂halfPlaneArea)

lemma normalizedRadialProfile_contDiff (R : ℝ) : ContDiff ℝ ∞ (normalizedRadialProfile R) := by
  unfold normalizedRadialProfile
  apply ContDiff.div_const
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const R))

lemma normalizedRadialProfile_actual (R : ℝ) (w : ℍ) (p : ℝ × ℝ) :
    normalizedRadialProfile R (radialArgument w.re w.im p) =
      ambientSeed R w p / (∫ v, smoothSeed R I v ∂halfPlaneArea) := by
  unfold normalizedRadialProfile radialArgument ambientSeed
  rw [sub_sq_comm p.1 w.re, sub_sq_comm p.2 w.im]

/-- Actual bilateral hyperbolic Laplacian of the normalized smooth radial seed. -/
lemma normalizedSeed_bilateral_laplacian (R : ℝ) (z w : ℍ) :
    hyperbolicLaplacian (fun p => ambientSeed R w p /
      (∫ v, smoothSeed R I v ∂halfPlaneArea)) z =
    hyperbolicLaplacian (fun p => ambientSeed R z p /
      (∫ v, smoothSeed R I v ∂halfPlaneArea)) w := by
  simpa only [normalizedRadialProfile_actual] using
    radial_profile_bilateral (normalizedRadialProfile_contDiff R) z w

#print axioms normalizedSeed_bilateral_laplacian
#print axioms radial_profile_bilateral
#print axioms radial_profile_partialXX
end Auxiliary.WeakSpectralSmoothing20261016
