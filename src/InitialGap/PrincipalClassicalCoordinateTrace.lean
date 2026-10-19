import InitialGap.PrincipalLocalSecondGreen
import InitialGap.HeightLaplacian

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory Metric
open scoped ContDiff
namespace InitialGap.PrincipalClassicalCoordinateTrace20261016
open PrincipalLocalSecondGreen20261016 SphericalMultiplier20261016

/-- Real coordinate expression of an actual complex scalar function. -/
def realCoordinates (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

lemma deriv_horizontal (f : ℂ → ℝ) (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * Complex.I)) x =
      coordinateDeriv 1 f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  exact ((hf _).hasFDerivAt.comp_hasDerivAt x
    (Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * Complex.I))).deriv

lemma deriv_vertical (f : ℂ → ℝ) (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I)) y =
      coordinateDeriv Complex.I f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul,
    coordinateDeriv, Function.comp_def] using ((hf _).hasFDerivAt.comp_hasDerivAt y
    ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (x : ℂ))).deriv

/-- The two real `deriv` operations used by the primary classical Laplacian
agree exactly with the two actual Fréchet derivatives in the horizontal direction. -/
theorem partialXX_realCoordinates (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialXX (realCoordinates f) p =
      coordinateDeriv 1 (coordinateDeriv 1 f) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  unfold partialXX realCoordinates
  have he : (fun x : ℝ => deriv (fun u : ℝ => f ((u : ℂ) + (p.2 : ℂ) * Complex.I)) x) =
      (fun x : ℝ => coordinateDeriv 1 f ((x : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    funext x
    exact deriv_horizontal f (hf.differentiable (by simp)) x p.2
  rw [he]
  exact deriv_horizontal (coordinateDeriv 1 f)
    ((coordinateDeriv_smooth 1 f hf).differentiable (by simp)) p.1 p.2

theorem partialYY_realCoordinates (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialYY (realCoordinates f) p =
      coordinateDeriv Complex.I (coordinateDeriv Complex.I f)
        ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  unfold partialYY realCoordinates
  have he : (fun y : ℝ => deriv (fun v : ℝ => f ((p.1 : ℂ) + (v : ℂ) * Complex.I)) y) =
      (fun y : ℝ => coordinateDeriv Complex.I f ((p.1 : ℂ) + (y : ℂ) * Complex.I)) := by
    funext y
    exact deriv_vertical f (hf.differentiable (by simp)) p.1 y
  rw [he]
  exact deriv_vertical (coordinateDeriv Complex.I f)
    ((coordinateDeriv_smooth Complex.I f hf).differentiable (by simp)) p.1 p.2

/-- Exact sign and scale agreement with the original primary classical operator. -/
theorem primary_hyperbolicLaplacian_eq_trace (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z : ℍ) :
    hyperbolicLaplacian (realCoordinates f) z =
      z.im ^ 2 * positiveCoordinateTrace f (z : ℂ) := by
  rw [hyperbolicLaplacian, partialXX_realCoordinates f hf, partialYY_realCoordinates f hf]
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = (z : ℂ) := by
    exact Complex.re_add_im _
  rw [hz]
  unfold positiveCoordinateTrace
  ring

end InitialGap.PrincipalClassicalCoordinateTrace20261016
