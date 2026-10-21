import Auxiliary.LocalRellich20261016.LocalInterface
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
open MeasureTheory Set
namespace Auxiliary.QuotientCompact20261016

/-- Restriction of genuine L2 classes along a dominated measure. -/
def smallerL2 {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (h : ν ≤ μ)
    (u : Lp ℝ 2 μ) : Lp ℝ 2 ν := ((Lp.memLp u).mono_measure h).toLp u

lemma smallerL2_ae {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (h : ν ≤ μ)
    (u : Lp ℝ 2 μ) : smallerL2 μ ν h u =ᵐ[ν] u := MemLp.coeFn_toLp _

lemma smallerL2_norm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (h : ν ≤ μ)
    (u : Lp ℝ 2 μ) : ‖smallerL2 μ ν h u‖ ≤ ‖u‖ := by
  rw [smallerL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top (eLpNorm_mono_measure _ h)

def smallerL2CLM {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (h : ν ≤ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := smallerL2 μ ν h
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [smallerL2_ae μ ν h (u+v), smallerL2_ae μ ν h u,
          smallerL2_ae μ ν h v, Lp.coeFn_add (smallerL2 μ ν h u) (smallerL2 μ ν h v),
          (ae_mono h (Lp.coeFn_add u v))] with x hs hu hv ha hb
        simp only [hs, ha, Pi.add_apply, hu, hv, hb]
      map_smul' := by
        intro r u
        apply Lp.ext
        filter_upwards [smallerL2_ae μ ν h (r • u), smallerL2_ae μ ν h u,
          Lp.coeFn_smul r (smallerL2 μ ν h u), ae_mono h (Lp.coeFn_smul r u)] with x hs hu ha hb
        change (smallerL2 μ ν h (r • u)) x = (r • smallerL2 μ ν h u) x
        simp only [hs, ha, Pi.smul_apply, hu, hb] }
    1 (by intro u; simpa using smallerL2_norm μ ν h u)

abbrev Plane := ℝ × ℝ

def planeComplex : Plane → ℂ := Complex.measurableEquivRealProd.symm

lemma planeComplex_measurePreserving :
    MeasurePreserving planeComplex (volume.prod volume) (volume : Measure ℂ) := by
  exact Complex.volume_preserving_equiv_real_prod.symm

/-- Exact Lebesgue coordinate isometry followed by contractive rectangle restriction. -/
def rectangleTransport (a b : Plane) :
    Lp ℝ 2 (volume : Measure ℂ) →L[ℝ] Auxiliary.LocalRellich20261016.ScalarL2 a b :=
  (smallerL2CLM (volume.prod volume) (Auxiliary.LocalRellich20261016.rectangleMeasure a b)
    Measure.restrict_le_self).comp
    (Lp.compMeasurePreservingₗᵢ ℝ planeComplex planeComplex_measurePreserving).toContinuousLinearMap

lemma rectangleTransport_norm (a b : Plane) (u : Lp ℝ 2 (volume : Measure ℂ)) :
    ‖rectangleTransport a b u‖ ≤ ‖u‖ := by
  exact (smallerL2_norm _ _ Measure.restrict_le_self _).trans_eq (Lp.norm_compMeasurePreserving u planeComplex_measurePreserving)

lemma rectangleTransport_ae (a b : Plane) (u : Lp ℝ 2 (volume : Measure ℂ)) :
    (rectangleTransport a b u : Plane → ℝ) =ᵐ[Auxiliary.LocalRellich20261016.rectangleMeasure a b]
      fun p => u (planeComplex p) := by
  exact (smallerL2_ae _ _ Measure.restrict_le_self _).trans
    (ae_mono Measure.restrict_le_self (Lp.coeFn_compMeasurePreserving u planeComplex_measurePreserving))

lemma rectangleTransport_congr (a b : Plane) (u : Lp ℝ 2 (volume : Measure ℂ))
    (f : ℂ → ℝ) (hf : u =ᵐ[volume] f) :
    (rectangleTransport a b u : Plane → ℝ) =ᵐ[Auxiliary.LocalRellich20261016.rectangleMeasure a b]
      fun p => f (planeComplex p) :=
  (rectangleTransport_ae a b u).trans
    (ae_mono Measure.restrict_le_self (planeComplex_measurePreserving.quasiMeasurePreserving.ae hf))

end Auxiliary.QuotientCompact20261016

namespace Auxiliary.QuotientCompact20261016
open MeasureTheory Set
/-- Restriction loses no norm when the actual representative is supported in the rectangle. -/
theorem rectangleTransport_norm_eq (a b : Plane) (u : Lp ℝ 2 (volume : Measure ℂ))
    (f : ℂ → ℝ) (hf : u =ᵐ[volume] f)
    (hs : Function.support (f ∘ planeComplex) ⊆ Icc a.1 b.1 ×ˢ Icc a.2 b.2) :
    ‖rectangleTransport a b u‖ = ‖u‖ := by
  calc
    ‖rectangleTransport a b u‖ =
        (eLpNorm (f ∘ planeComplex) 2 (Auxiliary.LocalRellich20261016.rectangleMeasure a b)).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (rectangleTransport_congr a b u f hf))
    _ = (eLpNorm (f ∘ planeComplex) 2 (volume.prod volume)).toReal := by
      have hfm : AEStronglyMeasurable (f ∘ planeComplex) (volume.prod volume) :=
        (Lp.aestronglyMeasurable
          (Lp.compMeasurePreserving planeComplex planeComplex_measurePreserving u)).congr
            ((Lp.coeFn_compMeasurePreserving u planeComplex_measurePreserving).trans
              (planeComplex_measurePreserving.quasiMeasurePreserving.ae hf))
      rw [Auxiliary.LocalRellich20261016.rectangleMeasure,
        eLpNorm_restrict_eq_of_support_subset hfm hs]
    _ = ‖Lp.compMeasurePreserving planeComplex planeComplex_measurePreserving u‖ := by
      rw [Lp.norm_def]
      apply congrArg ENNReal.toReal
      exact (eLpNorm_congr_ae ((Lp.coeFn_compMeasurePreserving u planeComplex_measurePreserving).trans
        (planeComplex_measurePreserving.quasiMeasurePreserving.ae hf))).symm
    _ = ‖u‖ := Lp.norm_compMeasurePreserving u planeComplex_measurePreserving
end Auxiliary.QuotientCompact20261016
