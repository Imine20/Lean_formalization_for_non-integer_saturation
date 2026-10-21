import Auxiliary.QuotientCompact20261016.RectangleTransport
import InitialGap.PrincipalGradientHilbertForm

noncomputable section
open MeasureTheory Set Topology Filter Metric UpperHalfPlane
open scoped ContDiff
namespace Auxiliary.QuotientCompact20261016
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalComplexAtlas20261016
open InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalL2GradientDomain20261016
open InitialGap.PrincipalActualCutoffTransport20261016
open InitialGap.PrincipalCutoffLimits20261016
open InitialGap.PrincipalCutoffGradient20261016
open InitialGap.PrincipalLocalWeakTesting20261016
open InitialGap.PrincipalInvariantEnergy20261016
open InitialGap.PrincipalWeightedCutoff20261016
open InitialGap.PrincipalGradientOperator20261016
open InitialGap.PrincipalScalarLocalControl20261016

lemma planeComplex_contDiff : ContDiff ℝ ∞ planeComplex :=
  Complex.equivRealProdCLM.symm.contDiff

lemma plane_dx {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) :
    Auxiliary.LocalRellich20261016.dx (f ∘ planeComplex) p = fderiv ℝ f (planeComplex p) 1 := by
  rw [Auxiliary.LocalRellich20261016.dx, fderiv_comp p
    (hf.differentiable (by norm_num) _) (planeComplex_contDiff.differentiable (by simp) _)]
  rw [show fderiv ℝ planeComplex p = Complex.equivRealProdCLM.symm.toContinuousLinearMap from
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.fderiv]
  rfl

lemma plane_dy {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) :
    Auxiliary.LocalRellich20261016.dy (f ∘ planeComplex) p = fderiv ℝ f (planeComplex p) Complex.I := by
  rw [Auxiliary.LocalRellich20261016.dy, fderiv_comp p
    (hf.differentiable (by norm_num) _) (planeComplex_contDiff.differentiable (by simp) _)]
  rw [show fderiv ℝ planeComplex p = Complex.equivRealProdCLM.symm.toContinuousLinearMap from
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.fderiv]
  rfl

variable (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (q : PrincipalSurface N) (c : ℂ) (χ : ContDiffBump c)

/-- Both product-rule terms are retained as bounded maps on the genuine Hilbert domain. -/
def derivativeLocalization (v : ℂ) : HilbertDomain N →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  (directionL2 v).comp ((vectorCutoff N hN.out q c χ).comp (gradientProjection N)) +
    (derivativeCutoff N hN.out q c χ v).comp (scalarInclusion N)

def rectangleGraphMap (a b : Plane) :
    HilbertDomain N →L[ℝ] Auxiliary.LocalRellich20261016.GraphAmbient a b :=
  ((rectangleTransport a b).comp ((scalarCutoff N hN.out q c χ).comp (scalarInclusion N))).prod
    (((rectangleTransport a b).comp (derivativeLocalization N q c χ 1)).prod
      ((rectangleTransport a b).comp (derivativeLocalization N q c χ Complex.I)))

variable (hχ : closedBall c χ.rOut ⊆ (complexChart N hN.out q).target)

include hχ in
lemma rectangleGraphMap_core (a b : Plane) (u : scalarL2Core N) :
    rectangleGraphMap N q c χ a b (coreHilbertLift N u) ∈
      Auxiliary.LocalRellich20261016.actualCoreGraph a b := by
  let f := (scalarCoreEquiv N).symm u
  let g : ℂ → ℝ := fun w => χ w * scalarLift N f w
  have hg : ContDiff ℝ 1 g :=
    (cutoffLift_contDiff N f f.property.1 c χ (cutoff_upper N hN.out q c χ hχ)).of_le (by simp)
  have hs : scalarCutoff N hN.out q c χ (scalarInclusion N (coreHilbertLift N u)) =
      (cutoffLift_memLp N f c χ (cutoff_upper N hN.out q c χ hχ)).toLp g := by
    rw [scalar_coreHilbertLift, ← scalarOperator_coreRepresentative N u]
    exact (scalarCutoff_class N hN.out q c χ hχ f).symm
  have hd (v : ℂ) : derivativeLocalization N q c χ v (coreHilbertLift N u) =
      (cutoffLift_derivative_memLp N f c χ (cutoff_upper N hN.out q c χ hχ) v).toLp
        (fun w => fderiv ℝ g w v) := by
    simpa [derivativeLocalization, scalar_coreHilbertLift, gradient_coreHilbertLift,
      l2GradientOperator, f, ← scalarOperator_coreRepresentative N u] using
      (cutoffDerivative_class N hN.out q c χ hχ f v).symm
  refine ⟨g ∘ planeComplex, hg.comp (planeComplex_contDiff.of_le (by simp)), ?_, ?_, ?_⟩
  · change (rectangleTransport a b (scalarCutoff N hN.out q c χ
      (scalarInclusion N (coreHilbertLift N u))) : Plane → ℝ) =ᵐ[_] g ∘ planeComplex
    rw [hs]
    exact rectangleTransport_congr a b _ g (MemLp.coeFn_toLp _)
  · change (rectangleTransport a b (derivativeLocalization N q c χ 1
      (coreHilbertLift N u)) : Plane → ℝ) =ᵐ[_] Auxiliary.LocalRellich20261016.dx (g ∘ planeComplex)
    rw [hd]
    have ht := rectangleTransport_congr a b
      ((cutoffLift_derivative_memLp N f c χ (cutoff_upper N hN.out q c χ hχ) 1).toLp
        (fun w => fderiv ℝ g w 1))
      (fun w => fderiv ℝ g w 1) (MemLp.coeFn_toLp _)
    exact ht.trans (ae_of_all _ (fun p => (plane_dx hg p).symm))
  · change (rectangleTransport a b (derivativeLocalization N q c χ Complex.I
      (coreHilbertLift N u)) : Plane → ℝ) =ᵐ[_] Auxiliary.LocalRellich20261016.dy (g ∘ planeComplex)
    rw [hd]
    have ht := rectangleTransport_congr a b
      ((cutoffLift_derivative_memLp N f c χ (cutoff_upper N hN.out q c χ hχ) Complex.I).toLp
        (fun w => fderiv ℝ g w Complex.I))
      (fun w => fderiv ℝ g w Complex.I) (MemLp.coeFn_toLp _)
    exact ht.trans (ae_of_all _ (fun p => (plane_dy hg p).symm))

include hχ in
/-- Density in the original WithLp 2 norm extends the constructed core chart map
into the complete local MAX graph. No equivalence of these norms is assumed. -/
theorem rectangleGraphMap_mem (a b : Plane) (u : HilbertDomain N) :
    rectangleGraphMap N q c χ a b u ∈ Auxiliary.LocalRellich20261016.actualH1 a b := by
  have hc : IsClosed {v : HilbertDomain N | rectangleGraphMap N q c χ a b v ∈
      Auxiliary.LocalRellich20261016.actualH1 a b} :=
    (Auxiliary.LocalRellich20261016.actualCoreGraph a b).isClosed_topologicalClosure.preimage
      (rectangleGraphMap N q c χ a b).continuous
  have hs : Set.range (coreHilbertLift N) ⊆ {v : HilbertDomain N |
      rectangleGraphMap N q c χ a b v ∈ Auxiliary.LocalRellich20261016.actualH1 a b} := by
    rintro _ ⟨v,rfl⟩
    exact Auxiliary.LocalRellich20261016.core_mem_actualH1
      (rectangleGraphMap_core N q c χ hχ a b v)
  exact closure_minimal hs hc ((coreHilbertLift_denseRange N) u)

/-- Actual bounded localization, with its derivative coordinates constructed above. -/
def graphLocalization (a b : Plane) :
    HilbertDomain N →L[ℝ] Auxiliary.LocalRellich20261016.actualH1 a b :=
  (rectangleGraphMap N q c χ a b).codRestrict _ (rectangleGraphMap_mem N q c χ hχ a b)

theorem localized_scalar_compact {a b : Plane} (hx : a.1 < b.1) (hy : a.2 < b.2) :
    IsCompactOperator ((Auxiliary.LocalRellich20261016.scalarInclusion a b).comp
      (graphLocalization N q c χ hχ a b)) :=
  Auxiliary.LocalRellich20261016.local_rellich_comp hx hy (graphLocalization N q c χ hχ a b)

end Auxiliary.QuotientCompact20261016

namespace Auxiliary.QuotientCompact20261016
open MeasureTheory
open InitialGap.AnalyticDensity20261016 InitialGap.PrincipalGradientHilbertForm20261016
open InitialGap.PrincipalActualCutoffTransport20261016 InitialGap.PrincipalCutoffLimits20261016

lemma directionL2_norm (v : ℂ) (g : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖directionL2 v g‖ ≤ ‖v‖ * ‖g‖ := by
  apply ((directionL2 v).le_opNorm g).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg g)
  exact ((innerSL ℝ v).norm_compLpL_le).trans_eq (innerSL_apply_norm ℝ v)

/-- Explicit comparison to the original Hilbert norm, including the scalar times
cutoff-derivative term as well as the cutoff times gradient term. -/
theorem derivativeLocalization_norm (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (q : PrincipalSurface N) (c : ℂ) (χ : ContDiffBump c) (v : ℂ) (u : HilbertDomain N) :
    ‖derivativeLocalization N q c χ v u‖ ≤
      (‖v‖ + cutoffHeight c χ * derivativeBound c χ v) * ‖u‖ := by
  have hs : ‖scalarInclusion N u‖ ≤ ‖u‖ := by
    change ‖scalarLinear N u‖ ≤ ‖u‖
    simpa only [one_mul] using scalarLinear_bound N u
  have hg : ‖gradientProjection N u‖ ≤ ‖u‖ := by
    change ‖gradientLinear N u‖ ≤ ‖u‖
    simpa only [one_mul] using gradientLinear_bound N u
  change ‖directionL2 v (vectorCutoff N hN.out q c χ (gradientProjection N u)) +
    derivativeCutoff N hN.out q c χ v (scalarInclusion N u)‖ ≤ _
  calc
    _ ≤ ‖directionL2 v (vectorCutoff N hN.out q c χ (gradientProjection N u))‖ +
        ‖derivativeCutoff N hN.out q c χ v (scalarInclusion N u)‖ := norm_add_le _ _
    _ ≤ ‖v‖ * ‖u‖ + (cutoffHeight c χ * derivativeBound c χ v) * ‖u‖ := by
      apply add_le_add
      · exact (directionL2_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((vectorCutoff_norm N hN.out q c χ _).trans hg) (norm_nonneg _))
      · exact (derivativeCutoff_norm N hN.out q c χ v _).trans
          (mul_le_mul_of_nonneg_left hs
            (mul_nonneg (le_max_left _ _) (derivativeBound_nonneg c χ v)))
    _ = _ := by ring

/-- The local MAX graph norm is bounded above by a derived finite constant times
the original WithLp 2 norm. This is a one-way localization estimate. -/
theorem graphLocalization_norm (N : ℕ) [NeZero N] [hN : Fact (3 ≤ N)]
    (q : PrincipalSurface N) (c : ℂ) (χ : ContDiffBump c)
    (hχ : Metric.closedBall c χ.rOut ⊆ (InitialGap.PrincipalComplexAtlas20261016.complexChart N hN.out q).target)
    (a b : Plane) (u : HilbertDomain N) :
    ‖graphLocalization N q c χ hχ a b u‖ ≤
      max (cutoffHeight c χ)
        (max (1 + cutoffHeight c χ * derivativeBound c χ 1)
          (1 + cutoffHeight c χ * derivativeBound c χ Complex.I)) * ‖u‖ := by
  have hs : ‖scalarInclusion N u‖ ≤ ‖u‖ := by
    change ‖scalarLinear N u‖ ≤ ‖u‖
    simpa only [one_mul] using scalarLinear_bound N u
  have h0 : ‖rectangleTransport a b (scalarCutoff N hN.out q c χ (scalarInclusion N u))‖ ≤
      cutoffHeight c χ * ‖u‖ :=
    (rectangleTransport_norm _ _ _).trans ((scalarCutoff_norm N hN.out q c χ _).trans
      (mul_le_mul_of_nonneg_left hs (le_max_left _ _)))
  have h1 := (rectangleTransport_norm a b (derivativeLocalization N q c χ 1 u)).trans
    (derivativeLocalization_norm N q c χ 1 u)
  have hI := (rectangleTransport_norm a b (derivativeLocalization N q c χ Complex.I u)).trans
    (derivativeLocalization_norm N q c χ Complex.I u)
  simp only [norm_one, Complex.norm_I] at h1 hI
  change max ‖rectangleTransport a b (scalarCutoff N hN.out q c χ (scalarInclusion N u))‖
    (max ‖rectangleTransport a b (derivativeLocalization N q c χ 1 u)‖
      ‖rectangleTransport a b (derivativeLocalization N q c χ Complex.I u)‖) ≤ _
  rw [max_mul_of_nonneg _ _ (norm_nonneg u), max_mul_of_nonneg _ _ (norm_nonneg u)]
  exact max_le_max h0 (max_le_max h1 hI)
end Auxiliary.QuotientCompact20261016
