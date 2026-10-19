import InitialGap.PrincipalHilbertNonescape
import InitialGap.PrincipalWeakEnergy

/-! Quadratic remainder limits for the actual principal Hilbert form domain.
This source is initially a proof draft: native acceptance is a separate gate.
Every cross term has one FIXED argument. No jointly weak-continuous inner product,
remainder-deficit certificate, compactness certificate or minimizer is assumed. -/
noncomputable section
open Filter Topology

namespace Auxiliary.HilbertRayleighRemainders20261016
open Auxiliary.HilbertWeakCompactness20261016
open Auxiliary.HilbertWeakContinuity20261016
open Auxiliary.HilbertWeakEnergy20261016

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Expansion of a squared norm about the fixed weak limit; no joint weak continuity. -/
theorem mapNormSq_sub_tendsto {ι : Type*} (T : H →L[ℝ] K)
    (l : Filter ι) (u : ι → H) (x : H) (r : ℝ)
    (hweak : Tendsto (fun i => weakRiesz H (u i)) l (𝓝 (weakRiesz H x)))
    (hnorm : Tendsto (fun i => ‖T (u i)‖ ^ 2) l (𝓝 r)) :
    Tendsto (fun i => ‖T (u i - x)‖ ^ 2) l (𝓝 (r - ‖T x‖ ^ 2)) := by
  have hinner := mapInner_tendsto T (T x) l u x hweak
  have h := (hnorm.sub ((tendsto_const_nhds :
    Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 2)).mul hinner)).add
    (tendsto_const_nhds : Tendsto (fun _ : ι => ‖T x‖ ^ 2) l (𝓝 (‖T x‖ ^ 2)))
  have heq : (fun i => ‖T (u i - x)‖ ^ 2) =
      (fun i => ‖T (u i)‖ ^ 2 - 2 * inner ℝ (T (u i)) (T x) + ‖T x‖ ^ 2) := by
    funext i
    rw [map_sub, norm_sub_sq_real]
  rw [heq]
  have hvalue : r - 2 * inner ℝ (T x) (T x) + ‖T x‖ ^ 2 = r - ‖T x‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  simpa only [hvalue] using h

/-- The weak lower bound is derived from actual lower semicontinuity and BOTH limits. -/
theorem mapNormSq_le_of_weak_tendsto {ι : Type*} (T : H →L[ℝ] K)
    (l : Filter ι) [NeBot l] (u : ι → H) (x : H) (r : ℝ)
    (hweak : Tendsto (fun i => weakRiesz H (u i)) l (𝓝 (weakRiesz H x)))
    (hnorm : Tendsto (fun i => ‖T (u i)‖ ^ 2) l (𝓝 r)) : ‖T x‖ ^ 2 ≤ r := by
  by_contra hnot
  obtain ⟨a, hra, hax⟩ := exists_between (lt_of_not_ge hnot)
  have ha : a < ‖T (rieszInverse H (weakRiesz H x))‖ ^ 2 := by
    simpa only [rieszInverse_weakRiesz] using hax
  have hlarge : ∀ᶠ i in l, a < ‖T (u i)‖ ^ 2 := by
    simpa only [rieszInverse_weakRiesz] using
      hweak.eventually ((mapNormSq_lowerSemicontinuous T) (weakRiesz H x) a ha)
  have hsmall : ∀ᶠ i in l, ‖T (u i)‖ ^ 2 < a :=
    hnorm.eventually (Iio_mem_nhds hra)
  obtain ⟨i, hi, hj⟩ := (hlarge.and hsmall).exists
  exact (lt_asymm hi hj)

end Auxiliary.HilbertRayleighRemainders20261016

namespace InitialGap.PrincipalRayleighRemainders20261016
open PrincipalGradientHilbertForm20261016 PrincipalClosedGradient20261016
open PrincipalHilbertNonescape20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016
open Auxiliary.HilbertWeakEnergy20261016 Auxiliary.HilbertRayleighRemainders20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

/-- The mass lost by a weakly convergent net is the ACTUAL scalar remainder limit. -/
theorem scalar_remainder_tendsto {ι : Type*} (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (hweak : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x)))
    (hmass : Tendsto (fun i => ‖scalarInclusion N (u i)‖ ^ 2) l (𝓝 1)) :
    Tendsto (fun i => ‖scalarInclusion N (u i - x)‖ ^ 2) l
      (𝓝 (1 - ‖scalarInclusion N x‖ ^ 2)) :=
  mapNormSq_sub_tendsto (scalarInclusion N) l u x 1 hweak hmass

/-- The energy lost by a weakly convergent net is the ACTUAL gradient remainder limit. -/
theorem gradient_remainder_tendsto {ι : Type*} (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N) (lam : ℝ)
    (hweak : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x)))
    (henergy : Tendsto (fun i => ‖gradientProjection N (u i)‖ ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => ‖gradientProjection N (u i - x)‖ ^ 2) l
      (𝓝 (lam - ‖gradientProjection N x‖ ^ 2)) :=
  mapNormSq_sub_tendsto (gradientProjection N) l u x lam hweak henergy

/-- Strong convergence of the actual compact-head images makes their remainders vanish.
Strong convergence is a natural convergence condition here, not supplied compactness. -/
theorem core_remainder_tendsto_zero {ι : Type*} (Y : ℝ) (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (hcore : Tendsto (fun i => coreRestriction N Y (scalarInclusion N (u i))) l
      (𝓝 (coreRestriction N Y (scalarInclusion N x)))) :
    Tendsto (fun i => ‖coreRestriction N Y (scalarInclusion N (u i - x))‖ ^ 2) l
      (𝓝 0) := by
  have hc : Tendsto (fun _ : ι => coreRestriction N Y (scalarInclusion N x)) l
      (𝓝 (coreRestriction N Y (scalarInclusion N x))) := tendsto_const_nhds
  simpa only [map_sub, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
    (hcore.sub hc).norm.pow 2

/-- Applying the PROVED actual-HG nonescape inequality to the remainders gives the deficit.
Neither this deficit nor any desired norm-retention/minimizer statement is an input. -/
theorem actual_nonescape_deficit {ι : Type*} (Y : ℝ) (hY : 1 ≤ Y)
    (l : Filter ι) [NeBot l] (u : ι → HilbertDomain N) (x : HilbertDomain N) (lam : ℝ)
    (hweak : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x)))
    (hmass : Tendsto (fun i => ‖scalarInclusion N (u i)‖ ^ 2) l (𝓝 1))
    (henergy : Tendsto (fun i => ‖gradientProjection N (u i)‖ ^ 2) l (𝓝 lam))
    (hcore : Tendsto (fun i => coreRestriction N Y (scalarInclusion N (u i))) l
      (𝓝 (coreRestriction N Y (scalarInclusion N x)))) :
    1 - ‖scalarInclusion N x‖ ^ 2 ≤ 8 * (lam - ‖gradientProjection N x‖ ^ 2) := by
  have hm := scalar_remainder_tendsto N l u x hweak hmass
  have he := gradient_remainder_tendsto N l u x lam hweak henergy
  have hc := core_remainder_tendsto_zero N Y l u x hcore
  have hr : Tendsto (fun i =>
      (1 + 32 * CuspHardy.cutoffC ^ 2) *
        ‖coreRestriction N Y (scalarInclusion N (u i - x))‖ ^ 2 +
      8 * ‖gradientProjection N (u i - x)‖ ^ 2) l
      (𝓝 (8 * (lam - ‖gradientProjection N x‖ ^ 2))) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds : Tendsto
        (fun _ : ι => 1 + 32 * CuspHardy.cutoffC ^ 2) l
        (𝓝 (1 + 32 * CuspHardy.cutoffC ^ 2))).mul hc).add
      ((tendsto_const_nhds : Tendsto (fun _ : ι => (8 : ℝ)) l (𝓝 8)).mul he)
  exact le_of_tendsto_of_tendsto hm hr
    (Filter.Eventually.of_forall (fun i => actual_hilbert_nonescape N Y hY (u i - x)))

end InitialGap.PrincipalRayleighRemainders20261016
