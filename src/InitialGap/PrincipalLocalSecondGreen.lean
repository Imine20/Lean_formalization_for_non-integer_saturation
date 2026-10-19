import InitialGap.PrincipalLocalWeakTesting

noncomputable section
open UpperHalfPlane Topology Filter MeasureTheory Metric
open scoped ContDiff
namespace InitialGap.PrincipalLocalSecondGreen20261016
open AnalyticDensity20261016 PrincipalInvariantEnergy20261016 PrincipalCompactEnergy20261016
open PrincipalLocalWeakTesting20261016

/-- Directional derivative in the actual complex coordinate plane, over the reals. -/
def coordinateDeriv (v : ℂ) (f : ℂ → ℝ) : ℂ → ℝ := fun w => fderiv ℝ f w v

lemma coordinateDeriv_smooth (v : ℂ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordinateDeriv v f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma coordinateDeriv_tsupport (v : ℂ) (f : ℂ → ℝ) :
    tsupport (coordinateDeriv v f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro w hw
  apply support_fderiv_subset ℝ
  intro he
  apply hw
  simp [coordinateDeriv, he]

lemma coordinateDeriv_compact (v : ℂ) (f : ℂ → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (coordinateDeriv v f) :=
  hf.of_isClosed_subset isClosed_closure (coordinateDeriv_tsupport v f)

/-- Genuine second-order Green identity in one real direction inside an actual
quotient test chart. Every derivative is computed from the original scalar lift. -/
theorem scalarLift_directional_green (N : ℕ) (f : PrincipalSurface N → ℝ)
    (hf : SmoothScalar N f) (c : ℂ) (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ {w : ℂ | 0 < w.im})
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ ball c χ.rIn) (v : ℂ) :
    (∫ w : ℂ, coordinateDeriv v ψ w * coordinateDeriv v (scalarLift N f) w) =
      - ∫ w : ℂ, coordinateDeriv v (coordinateDeriv v ψ) w * scalarLift N f w := by
  exact scalarLift_local_integration_by_parts N f hf c χ hχ
    (coordinateDeriv v ψ) (coordinateDeriv_smooth v ψ hψ)
    (coordinateDeriv_compact v ψ hcψ)
    ((coordinateDeriv_tsupport v ψ).trans hsψ) v

/-- The sign of the local positive operator is the negative Euclidean trace. -/
def positiveCoordinateTrace (ψ : ℂ → ℝ) (w : ℂ) : ℝ :=
  -(coordinateDeriv 1 (coordinateDeriv 1 ψ) w +
    coordinateDeriv Complex.I (coordinateDeriv Complex.I ψ) w)

lemma positiveCoordinateTrace_tsupport (ψ : ℂ → ℝ) :
    tsupport (positiveCoordinateTrace ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ isClosed_closure
  intro w hw
  by_contra hn
  have h1 : coordinateDeriv 1 (coordinateDeriv 1 ψ) w = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn ((coordinateDeriv_tsupport 1 ψ)
      ((coordinateDeriv_tsupport 1 (coordinateDeriv 1 ψ)) h))
  have hI : coordinateDeriv Complex.I (coordinateDeriv Complex.I ψ) w = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn ((coordinateDeriv_tsupport Complex.I ψ)
      ((coordinateDeriv_tsupport Complex.I (coordinateDeriv Complex.I ψ)) h))
  apply hw
  simp [positiveCoordinateTrace, h1, hI]

lemma positiveCoordinateTrace_compact (ψ : ℂ → ℝ) (hcψ : HasCompactSupport ψ) :
    HasCompactSupport (positiveCoordinateTrace ψ) :=
  hcψ.of_isClosed_subset isClosed_closure (positiveCoordinateTrace_tsupport ψ)

end InitialGap.PrincipalLocalSecondGreen20261016
