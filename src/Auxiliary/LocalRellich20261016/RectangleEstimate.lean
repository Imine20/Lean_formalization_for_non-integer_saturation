import Auxiliary.LocalRellich20261016.RectanglePoincare

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
namespace Auxiliary.LocalRellich20261016

/-- The actual (unnormalized) horizontal coordinate energy of a slice. -/
def horizontalEnergy (f : ℝ × ℝ → ℝ) (a b y : ℝ) : ℝ :=
  ∫ x in Icc a b, (dx f (x,y))^2

def verticalEnergy (f : ℝ × ℝ → ℝ) (c d x : ℝ) : ℝ :=
  ∫ y in Icc c d, (dy f (x,y))^2

theorem horizontalEnergy_continuous (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    Continuous (horizontalEnergy f a b) := by
  apply continuous_parametric_integral_of_continuous (s := Icc a b) _ isCompact_Icc
  exact ((continuous_dx f hf).comp (continuous_snd.prodMk continuous_fst)).pow 2

theorem verticalEnergy_continuous (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (c d : ℝ) :
    Continuous (verticalEnergy f c d) := by
  apply continuous_parametric_integral_of_continuous (s := Icc c d) _ isCompact_Icc
  exact (continuous_dy f hf).pow 2

/-- Fubini for continuous functions on the precise rectangle measure. -/
theorem rectangle_integral (g : ℝ × ℝ → ℝ) (hg : Continuous g) (a b : ℝ × ℝ) :
    (∫ p, g p ∂rectangleMeasure a b) =
      ∫ x in Icc a.1 b.1, ∫ y in Icc a.2 b.2, g (x,y) := by
  exact setIntegral_prod g (continuous_rectangle_integrable g hg a b)

theorem rectangle_integral_symm (g : ℝ × ℝ → ℝ) (hg : Continuous g) (a b : ℝ × ℝ) :
    (∫ p, g p ∂rectangleMeasure a b) =
      ∫ y in Icc a.2 b.2, ∫ x in Icc a.1 b.1, g (x,y) := by
  change (∫ p, g p ∂(volume.prod volume).restrict _) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_symm g (by
    rw [Measure.prod_restrict]
    exact continuous_rectangle_integrable g hg a b)

theorem rectangle_mass {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (rectangleMeasure (a,c) (b,d)).real univ = (b-a)*(d-c) := by
  unfold rectangleMeasure Measure.real
  rw [Measure.restrict_apply_univ, Measure.prod_prod]
  simp only [Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

instance rectangle_finite (a b : ℝ × ℝ) : IsFiniteMeasure (rectangleMeasure a b) := by
  refine ⟨?_⟩
  rw [rectangleMeasure, Measure.restrict_apply_univ]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- Full two-dimensional mean Poincare bound with both actual coordinate energies. -/
theorem rectangle_poincare (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    let μ := rectangleMeasure (a,c) (b,d)
    let m := (∫ p, f p ∂μ) / μ.real univ
    (∫ p, (f p - m)^2 ∂μ) ≤
      2*(b-a)^2 * (∫ p, (dx f p)^2 ∂μ) +
      2*(d-c)^2 * (∫ p, (dy f p)^2 ∂μ) := by
  dsimp only
  let μ := rectangleMeasure (a,c) (b,d)
  let w := b-a
  let h := d-c
  let Ex := ∫ p, (dx f p)^2 ∂μ
  let Ey := ∫ p, (dy f p)^2 ∂μ
  let m := (∫ p, f p ∂μ) / μ.real univ
  have hw : 0 < w := sub_pos.mpr hab
  have hh : 0 < h := sub_pos.mpr hcd
  have hmass : μ.real univ = w*h := rectangle_mass hab.le hcd.le
  have hi (g : ℝ × ℝ → ℝ) (hg : Continuous g) : Integrable g μ :=
    continuous_rectangle_integrable g hg _ _
  have hvc := verticalEnergy_continuous f hf c d
  have hhc := horizontalEnergy_continuous f hf a b
  have hpair (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc c d) :
      (∫ q, (f p - f q)^2 ∂μ) ≤
        w*h * (2*w*horizontalEnergy f a b p.2) + 2*h^2*Ey := by
    have hib := hi (fun q => 2*w*horizontalEnergy f a b p.2 + 2*h*verticalEnergy f c d q.1)
      (continuous_const.add (continuous_const.mul (hvc.comp continuous_fst)))
    have hb := integral_mono_ae (hi (fun q => (f p - f q)^2) ((continuous_const.sub hf.continuous).pow 2)) hib ?_
    · have hv : (∫ q, verticalEnergy f c d q.1 ∂μ) = h * Ey := by
        rw [rectangle_integral (fun q => verticalEnergy f c d q.1) (hvc.comp continuous_fst)]
        simp only [integral_const, smul_eq_mul]
        have hm1 : (volume.restrict (Icc c d)).real univ = h := by
          simp [Measure.real, Real.volume_Icc, h, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)]
        rw [hm1, integral_const_mul]
        congr 1
        exact (rectangle_integral (fun p => (dy f p)^2) ((continuous_dy f hf).pow 2) (a,c) (b,d)).symm
      rw [integral_add (integrable_const _) ((hi (fun p => verticalEnergy f c d p.1) (hvc.comp continuous_fst)).const_mul _),
        integral_const, integral_const_mul, hv, hmass] at hb
      simp only [smul_eq_mul] at hb
      calc
        _ ≤ _ := hb
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
      have he := rectangle_pair_energy f hf hab.le hcd.le hp.1 hq.1 hp.2 hq.2
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hcd.le, ← integral_Icc_eq_integral_Ioc] at he
      change (f p - f q)^2 ≤ _
      dsimp [horizontalEnergy, verticalEnergy, w, h]
      nlinarith only [he]
  have hpoint (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc c d) :
      (f p-m)^2 ≤ 2*w*horizontalEnergy f a b p.2 + (2*h/w)*Ey := by
    have hj := mean_deviation_sq_le μ f (f p)
      (hi _ (continuous_const.sub hf.continuous))
      (hi _ ((continuous_const.sub hf.continuous).pow 2)) (hi _ hf.continuous)
      (by rw [hmass]; positivity)
    have hb := hpair p hp
    change (f p-m)^2 ≤ _ at hj
    rw [hmass] at hj
    have halg : (w*h * (2*w*horizontalEnergy f a b p.2) + 2*h^2*Ey) / (w*h) =
        2*w*horizontalEnergy f a b p.2 + (2*h/w)*Ey := by
      field_simp [ne_of_gt hw, ne_of_gt hh]
      <;> ring
    exact hj.trans ((div_le_div_of_nonneg_right hb (mul_pos hw hh).le).trans_eq halg)
  have hb := integral_mono_ae (hi _ ((hf.continuous.sub continuous_const).pow 2))
    (hi _ ((continuous_const.mul (hhc.comp continuous_snd)).add continuous_const))
    (by filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        exact hpoint p hp)
  have hx : (∫ p, horizontalEnergy f a b p.2 ∂μ) = w * Ex := by
    rw [rectangle_integral_symm (fun p => horizontalEnergy f a b p.2) (hhc.comp continuous_snd)]
    simp only [integral_const, smul_eq_mul]
    have hm1 : (volume.restrict (Icc a b)).real univ = w := by
      simp [Measure.real, Real.volume_Icc, w, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    rw [hm1, integral_const_mul]
    congr 1
    exact (rectangle_integral_symm (fun p => (dx f p)^2) ((continuous_dx f hf).pow 2) (a,c) (b,d)).symm
  change (∫ p, (f p-m)^2 ∂μ) ≤
    ∫ p, 2*w*horizontalEnergy f a b p.2 + (2*h/w)*Ey ∂μ at hb
  rw [integral_add ((hi (fun p => horizontalEnergy f a b p.2) (hhc.comp continuous_snd)).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, hx, hmass] at hb
  simp only [smul_eq_mul] at hb
  change (∫ p, (f p-m)^2 ∂μ) ≤ 2*w^2*Ex + 2*h^2*Ey
  have he : 2*w*(w*Ex) + w*h*((2*h/w)*Ey) = 2*w^2*Ex + 2*h^2*Ey := by
    field_simp [ne_of_gt hw, ne_of_gt hh]
    <;> ring
  exact hb.trans_eq he

end Auxiliary.LocalRellich20261016
