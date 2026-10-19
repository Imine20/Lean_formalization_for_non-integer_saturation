import InitialGap.ActualMultiplier
import InitialGap.HeightMeanClosed

/-! SOURCE-ONLY closed-interval actual multiplier. The actual cutoffSeed and
halfPlaneArea are retained. The genuine area/Fubini theorem and original
AffinePDE transport are reused; no desired multiplier or smoothing certificate
is assumed. This includes the harmonic PDE0 endpoint s1. -/
open scoped ContDiff
noncomputable section
namespace InitialGap.SphericalMultiplier20261016
open Real UpperHalfPlane MeasureTheory
open PositiveKernel20261016 AnalyticDensity20261016 RadialRows20261016

/-- Actual all-smooth real ambient eigenfunctions, including s0and1, at I. -/
theorem actual_eigenfunction_cutoff_multiplier_at_I_closed {f : ℝ × ℝ → ℝ} {s R : ℝ}
    (hs0 : 0≤s) (hs1 : s≤1) (hR : 0≤R)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x=s*(1-s)*f (x.re,x.im)) :
    (∫ x : ℍ, (cutoffSeed R I x).toReal*f (x.re,x.im) ∂halfPlaneArea)=
      cutoffTransform R s*f (0,1) := by
  have hh : cutoffTransform R s=
      ∫ t in radialParameterSet R, sinh t*(2*π*angularMean (heightModel s) t) :=
    cutoff_integral_eq_radial (heightModel_contDiffOn s) hR
  rw [cutoff_integral_eq_radial hf hR,hh]
  calc
    _ = ∫ t in radialParameterSet R,
        (sinh t*(2*π*angularMean (heightModel s) t))*f (0,1) := by
      apply setIntegral_congr_fun (radialParameterSet_measurable R)
      intro t ht
      dsimp only
      rw [actual_angularMean_height_comparison_closed hs0 hs1 hf hPDE ht.1.le]
      ring
    _ = _ := integral_mul_const _ _

/-- The SAME genuine multiplier at EVERY half-plane center, with original area. -/
theorem actual_eigenfunction_cutoff_multiplier_closed {f : ℝ × ℝ → ℝ} {s R : ℝ}
    (hs0 : 0≤s) (hs1 : s≤1) (hR : 0≤R)
    (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x=s*(1-s)*f (x.re,x.im)) (z : ℍ) :
    (∫ x : ℍ, (cutoffSeed R z x).toReal*f (x.re,x.im) ∂halfPlaneArea)=
      cutoffTransform R s*f (z.re,z.im) := by
  have h := actual_eigenfunction_cutoff_multiplier_at_I_closed hs0 hs1 hR
    (affinePullback_smooth hf z) (affinePullback_eigenfunction hf hPDE z)
  have hm := (affine_measurePreserving z).integral_comp
    (affineHomeomorph z).toMeasurableEquiv.measurableEmbedding
    (fun x : ℍ => (cutoffSeed R z x).toReal*f (x.re,x.im))
  calc
    _ = ∫ x : ℍ, (cutoffSeed R z (affine z x)).toReal*
        f ((affine z x).re,(affine z x).im) ∂halfPlaneArea := hm.symm
    _ = ∫ x : ℍ, (cutoffSeed R I x).toReal*
        (f ∘ affineAmbient z) (x.re,x.im) ∂halfPlaneArea := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hk : cutoffSeed R z (affine z x)=cutoffSeed R I x := by
        simpa only [affine_I] using affine_cutoff R z I x
      dsimp only
      rw [hk]
      simp
    _ = _ := by simpa [affineAmbient] using h

/-- Explicit actual harmonic endpoint at I: the premise is the true PDE0. -/
theorem actual_harmonic_cutoff_multiplier_at_I {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hR : 0≤R) (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x=0) :
    (∫ x : ℍ, (cutoffSeed R I x).toReal*f (x.re,x.im) ∂halfPlaneArea)=
      cutoffTransform R 1*f (0,1) := by
  apply actual_eigenfunction_cutoff_multiplier_at_I_closed (s:=1) (by norm_num) (by norm_num) hR hf
  intro x
  simpa only [sub_self,mul_zero,zero_mul] using hPDE x

/-- Explicit actual harmonic endpoint at ALL centers, without a mean certificate. -/
theorem actual_harmonic_cutoff_multiplier {f : ℝ × ℝ → ℝ} {R : ℝ}
    (hR : 0≤R) (hf : ContDiffOn ℝ ∞ f upperCoordinateDomain)
    (hPDE : ∀ x : ℍ, hyperbolicLaplacian f x=0) (z : ℍ) :
    (∫ x : ℍ, (cutoffSeed R z x).toReal*f (x.re,x.im) ∂halfPlaneArea)=
      cutoffTransform R 1*f (z.re,z.im) := by
  apply actual_eigenfunction_cutoff_multiplier_closed (s:=1) (by norm_num) (by norm_num) hR hf _ z
  intro x
  simpa only [sub_self,mul_zero,zero_mul] using hPDE x

end InitialGap.SphericalMultiplier20261016
