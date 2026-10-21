import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import InitialGap.PrincipalCutoffLimits
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory
open scoped Topology ContDiff ENNReal
namespace InitialGap.EuclideanComplex20261016
noncomputable section

/-- A local analytic prerequisite, on actual Euclidean coordinate space.
This module does not claim descent to the principal quotient. -/
abbrev CoordinatePlane := ℂ
abbrev CoordinateL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)

def smoothTestL2 (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : CoordinateL2 :=
  (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ

theorem smoothTestL2_inner (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (f : CoordinateL2) :
    inner ℝ (smoothTestL2 φ hφ hc) f = ∫ x, φ x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hφ.continuous.memLp_of_hasCompactSupport
    (p := (2 : ℝ≥0∞)) (μ := (volume : Measure CoordinatePlane)) hc).coeFn_toLp] with x hx
  simp [smoothTestL2, hx, RCLike.inner_apply, mul_comm]

/-- Distributional testing by genuine smooth compactly supported functions
separates actual Euclidean L² elements. No density certificate is assumed. -/
theorem smoothTests_separate (f : CoordinateL2)
    (hf : ∀ (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ), inner ℝ (smoothTestL2 φ hφ hc) f = 0) : f = 0 := by
  have hz : ∀ᵐ x, f x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp f).locallyIntegrable (by norm_num)) (by
        intro φ hφ hc
        simpa [smul_eq_mul, smoothTestL2_inner] using hf φ hφ hc)
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℝ 2 (volume : Measure CoordinatePlane)] with x hx hx0
  exact hx.trans hx0.symm

def derivativeTestL2 (e : CoordinatePlane) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : CoordinateL2 :=
  ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ e)).toLp (fun x => fderiv ℝ φ x e)

/-- The distributional directional derivative relation in actual coordinate L². -/
def HasWeakCoordinateDeriv (e : CoordinatePlane) (u v : CoordinateL2) : Prop :=
  ∀ (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
    inner ℝ (smoothTestL2 φ hφ hc) v = -inner ℝ (derivativeTestL2 e φ hφ hc) u

theorem weakCoordinateDeriv_unique (e : CoordinatePlane) (u v w : CoordinateL2)
    (hv : HasWeakCoordinateDeriv e u v) (hw : HasWeakCoordinateDeriv e u w) : v = w := by
  apply sub_eq_zero.mp
  apply smoothTests_separate
  intro φ hφ hc
  rw [inner_sub_right, hv φ hφ hc, hw φ hφ hc, sub_self]

/-- Closedness is proved from continuous L² pairings with actual derivative tests. -/
theorem weakCoordinateDeriv_closed (e : CoordinatePlane) :
    IsClosed {p : CoordinateL2 × CoordinateL2 | HasWeakCoordinateDeriv e p.1 p.2} := by
  simp only [HasWeakCoordinateDeriv, Set.setOf_forall]
  apply isClosed_iInter
  intro φ
  apply isClosed_iInter
  intro hφ
  apply isClosed_iInter
  intro hc
  exact isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_const.inner continuous_fst).neg

theorem weakCoordinateDeriv_zero (e : CoordinatePlane) :
    HasWeakCoordinateDeriv e 0 0 := by
  intro φ hφ hc
  simp

/-- Concrete sequential closability consequence in Euclidean L² coordinates. -/
theorem weakCoordinateDeriv_limit_zero (e : CoordinatePlane)
    (u v : ℕ → CoordinateL2) (w : CoordinateL2)
    (hu : Filter.Tendsto u Filter.atTop (𝓝 0))
    (hv : Filter.Tendsto v Filter.atTop (𝓝 w))
    (hd : ∀ n, HasWeakCoordinateDeriv e (u n) (v n)) : w = 0 := by
  have hw : HasWeakCoordinateDeriv e 0 w :=
    (weakCoordinateDeriv_closed e).mem_of_tendsto (hu.prodMk_nhds hv)
      (Filter.Eventually.of_forall hd)
  exact weakCoordinateDeriv_unique e 0 w 0 hw (weakCoordinateDeriv_zero e)

end
end InitialGap.EuclideanComplex20261016




open MeasureTheory
open scoped Topology ContDiff ENNReal
namespace InitialGap.EuclideanComplex20261016
noncomputable section

lemma derivativeTestL2_ae (e : CoordinatePlane) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (derivativeTestL2 e φ hφ hc : CoordinatePlane → ℝ) =ᵐ[volume]
      (fun x => fderiv ℝ φ x e) :=
  MemLp.coeFn_toLp _

lemma derivativeTestL2_inner (e : CoordinatePlane) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (f : CoordinateL2) :
    inner ℝ (derivativeTestL2 e φ hφ hc) f = ∫ x, fderiv ℝ φ x e * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [derivativeTestL2_ae e φ hφ hc] with x hx
  simp [hx, RCLike.inner_apply, mul_comm]

/-- Actual integration by parts identifies the ordinary derivative with the
closed weak derivative relation; the compact-support facts are proved here. -/
theorem smooth_hasWeakCoordinateDeriv (e : CoordinatePlane) (u : CoordinatePlane → ℝ)
    (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) :
    HasWeakCoordinateDeriv e (smoothTestL2 u hu hcu) (derivativeTestL2 e u hu hcu) := by
  intro φ hφ hcφ
  rw [smoothTestL2_inner, derivativeTestL2_inner]
  have hdu : Continuous (fun x => fderiv ℝ u x e) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ φ x e * u x) :=
    (hdφ.mul hu.continuous).integrable_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ e).mul_right
  have h2 : Integrable (fun x => φ x * fderiv ℝ u x e) :=
    (hφ.continuous.mul hdu).integrable_of_hasCompactSupport hcφ.mul_right
  have h3 : Integrable (fun x => φ x * u x) :=
    (hφ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hcφ.mul_right
  calc
    (∫ x, φ x * derivativeTestL2 e u hu hcu x) = ∫ x, φ x * fderiv ℝ u x e := by
      apply integral_congr_ae
      filter_upwards [derivativeTestL2_ae e u hu hcu] with x hx
      rw [hx]
    _ = - ∫ x, fderiv ℝ φ x e * u x :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
        (fun x _ => (hφ.differentiable (by simp)) x)
        (fun x _ => (hu.differentiable (by simp)) x)
    _ = - ∫ x, fderiv ℝ φ x e * smoothTestL2 u hu hcu x := by
      congr 1
      apply integral_congr_ae
      filter_upwards [(hu.continuous.memLp_of_hasCompactSupport
        (p := (2 : ℝ≥0∞)) (μ := (volume : Measure CoordinatePlane)) hcu).coeFn_toLp] with x hx
      rw [show smoothTestL2 u hu hcu x = u x from hx]

/-- Classical compactly supported smooth directional differentiation is closable
in actual Euclidean L². This does not claim closability on the principal quotient. -/
theorem classical_coordinate_closable (e : CoordinatePlane)
    (u : ℕ → CoordinatePlane → ℝ) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hc : ∀ n, HasCompactSupport (u n)) (w : CoordinateL2)
    (h0 : Filter.Tendsto (fun n => smoothTestL2 (u n) (hu n) (hc n)) Filter.atTop (𝓝 0))
    (hw : Filter.Tendsto (fun n => derivativeTestL2 e (u n) (hu n) (hc n))
      Filter.atTop (𝓝 w)) : w = 0 :=
  weakCoordinateDeriv_limit_zero e _ _ w h0 hw
    (fun n => smooth_hasWeakCoordinateDeriv e (u n) (hu n) (hc n))

end
end InitialGap.EuclideanComplex20261016
