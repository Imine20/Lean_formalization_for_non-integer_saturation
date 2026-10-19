import InitialGap.PrincipalWeightedCutoff

noncomputable section
open UpperHalfPlane MeasureTheory Topology Filter Metric
open scoped ENNReal
namespace InitialGap.PrincipalWeightedL2Transport20261016
open AnalyticDensity20261016 PrincipalLocalHomeomorphism20261016
open PrincipalComplexAtlas20261016 PrincipalWeightedCutoff20261016

variable {K : Type*} [NormedRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- Zero extension of multiplication after the actual inverse chart. -/
def weightedFn (N : ℕ) (hN : 3 ≤ N) (q : PrincipalSurface N)
    (a : ℂ → K) (f : PrincipalSurface N → K) : ℂ → K :=
  (complexChart N hN q).target.indicator (fun w => a w * f ((complexChart N hN q).symm w))

lemma weightedFn_ae (N : ℕ) [NeZero N] (hN : 3 ≤ N) (q : PrincipalSurface N)
    (a : ℂ → K) {f g : PrincipalSurface N → K}
    (hfg : f =ᵐ[principalBundleMeasure N] g) :
    weightedFn N hN q a f =ᵐ[volume] weightedFn N hN q a g := by
  have ht := chart_pullback_ae N hN q hfg
  change ∀ᵐ w ∂(volume : Measure ℂ).restrict (complexChart N hN q).target,
    f ((complexChart N hN q).symm w) = g ((complexChart N hN q).symm w) at ht
  rw [ae_restrict_iff' (complexChart N hN q).open_target.measurableSet] at ht
  filter_upwards [ht] with w hw
  by_cases hs : w ∈ (complexChart N hN q).target
  · simp only [weightedFn, Set.indicator_of_mem hs, hw hs]
  · simp [weightedFn, hs]

lemma weightedFn_memLp_norm (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (q : PrincipalSurface N) (a : ℂ → K) (ha : Measurable a)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ w ∈ (complexChart N hN q).target, w.im * ‖a w‖ ≤ C)
    (f : Lp K 2 (principalBundleMeasure N)) :
    ∃ h : MemLp (weightedFn N hN q a f) 2 volume,
      ‖h.toLp (weightedFn N hN q a f)‖ ≤ C * ‖f‖ := by
  have hmeas : Measurable (weightedFn N hN q a f) :=
    (ha.mul ((Lp.stronglyMeasurable f).measurable.comp
      (complexChart_inverse_measurable N hN q))).indicator
      (complexChart N hN q).open_target.measurableSet
  apply weighted_memLp_norm N hN q f _ hmeas.aestronglyMeasurable C hC
  · intro w hw
    simp [weightedFn, hw]
  · intro w hw
    rw [weightedFn, Set.indicator_of_mem hw]
    calc
      w.im * ‖a w * f ((complexChart N hN q).symm w)‖ ≤
          w.im * (‖a w‖ * ‖f ((complexChart N hN q).symm w)‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (le_of_lt (complexChart_target_im_pos N hN q w hw))
      _ = (w.im * ‖a w‖) * ‖f ((complexChart N hN q).symm w)‖ := by ring
      _ ≤ C * ‖f ((complexChart N hN q).symm w)‖ :=
        mul_le_mul_of_nonneg_right (hb w hw) (norm_nonneg _)

variable (N : ℕ) [NeZero N] (hN : 3 ≤ N) (q : PrincipalSurface N)
    (a : ℂ → K) (ha : Measurable a) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ w ∈ (complexChart N hN q).target, w.im * ‖a w‖ ≤ C)

def weightedL2 (f : Lp K 2 (principalBundleMeasure N)) : Lp K 2 (volume : Measure ℂ) :=
  (weightedFn_memLp_norm N hN q a ha C hC hb f).choose.toLp (weightedFn N hN q a f)

lemma weightedL2_ae (f : Lp K 2 (principalBundleMeasure N)) :
    weightedL2 N hN q a ha C hC hb f =ᵐ[volume] weightedFn N hN q a f :=
  MemLp.coeFn_toLp _

lemma weightedL2_norm (f : Lp K 2 (principalBundleMeasure N)) :
    ‖weightedL2 N hN q a ha C hC hb f‖ ≤ C * ‖f‖ :=
  (weightedFn_memLp_norm N hN q a ha C hC hb f).choose_spec

/-- Bounded real-linear transport on the original L² classes. -/
def weightedL2CLM : Lp K 2 (principalBundleMeasure N) →L[ℝ] Lp K 2 (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := weightedL2 N hN q a ha C hC hb
      map_add' := by
        intro f g
        apply Lp.ext
        have h := weightedFn_ae N hN q a (Lp.coeFn_add f g)
        filter_upwards [weightedL2_ae N hN q a ha C hC hb (f + g),
          weightedL2_ae N hN q a ha C hC hb f,
          weightedL2_ae N hN q a ha C hC hb g,
          Lp.coeFn_add (weightedL2 N hN q a ha C hC hb f)
            (weightedL2 N hN q a ha C hC hb g), h] with w hsum hf hg he hh
        rw [hsum, he, Pi.add_apply, hf, hg, hh]
        by_cases hw : w ∈ (complexChart N hN q).target
        · simp [weightedFn, hw, mul_add]
        · simp [weightedFn, hw]
      map_smul' := by
        intro r f
        apply Lp.ext
        have h := weightedFn_ae N hN q a (Lp.coeFn_smul r f)
        filter_upwards [weightedL2_ae N hN q a ha C hC hb (r • f),
          weightedL2_ae N hN q a ha C hC hb f,
          Lp.coeFn_smul r (weightedL2 N hN q a ha C hC hb f), h] with w hs hf he hh
        change _ = (r • weightedL2 N hN q a ha C hC hb f) w
        rw [hs, he, Pi.smul_apply, hf, hh]
        by_cases hw : w ∈ (complexChart N hN q).target
        · simp only [weightedFn, Set.indicator_of_mem hw, Pi.smul_apply, mul_smul_comm]
        · simp [weightedFn, hw] }
    C (weightedL2_norm N hN q a ha C hC hb)

lemma weightedL2_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → Lp K 2 (principalBundleMeasure N)) (g : Lp K 2 (principalBundleMeasure N))
    (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => weightedL2 N hN q a ha C hC hb (f i)) l
      (𝓝 (weightedL2 N hN q a ha C hC hb g)) :=
  (weightedL2CLM N hN q a ha C hC hb).continuous.tendsto g |>.comp hf

end InitialGap.PrincipalWeightedL2Transport20261016
