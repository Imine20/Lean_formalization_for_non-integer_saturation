import InitialGap.PrincipalRayleighRemainders
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual Rayleigh infimum, a genuinely constructed minimizing sequence,
and exact transport to a refining WeakDual filter. Draft; native is a separate gate. -/
noncomputable section
open Set Filter Topology
set_option maxHeartbeats 2000000

namespace Auxiliary.RayleighFilterTransport20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp] theorem weakRiesz_rieszInverse (φ : WeakDual ℝ H) :
    weakRiesz H (rieszInverse H φ) = φ := by
  obtain ⟨x, rfl⟩ := weakRiesz_surjective H φ
  simp only [rieszInverse_weakRiesz]

/-- Push a TRUE convergence through the actual refining IMAGE filter. There is no
claim that the original index filter or a subsequence converges strongly. -/
theorem refining_riesz_tendsto {ι A : Type*} [TopologicalSpace A]
    (l : Filter ι) (u : ι → H) (F : Filter (WeakDual ℝ H))
    (hF : F ≤ Filter.map (fun i => weakRiesz H (u i)) l)
    (f : H → A) (a : A) (hf : Tendsto (fun i => f (u i)) l (𝓝 a)) :
    Tendsto (fun φ => f (rieszInverse H φ)) F (𝓝 a) := by
  have hm : Tendsto (fun φ => f (rieszInverse H φ))
      (Filter.map (fun i => weakRiesz H (u i)) l) (𝓝 a) := by
    change Filter.map (fun φ => f (rieszInverse H φ))
      (Filter.map (fun i => weakRiesz H (u i)) l) ≤ 𝓝 a
    change Filter.map (fun i => f (u i)) l ≤ 𝓝 a at hf
    simpa only [Filter.map_map, Function.comp_def, rieszInverse_weakRiesz] using hf
  exact hm.mono_left hF

/-- Push eventual constraints/bounds from the original index to the new image filter. -/
theorem refining_riesz_eventually {ι : Type*} (l : Filter ι) (u : ι → H)
    (F : Filter (WeakDual ℝ H))
    (hF : F ≤ Filter.map (fun i => weakRiesz H (u i)) l)
    (P : H → Prop) (hP : ∀ᶠ i in l, P (u i)) :
    ∀ᶠ φ in F, P (rieszInverse H φ) := by
  have hm : ∀ᶠ φ in Filter.map (fun i => weakRiesz H (u i)) l,
      P (rieszInverse H φ) := by
    change ∀ᶠ i in l, P (rieszInverse H (weakRiesz H (u i)))
    simpa only [rieszInverse_weakRiesz] using hP
  exact hm.filter_mono hF

theorem refining_riesz_weak_tendsto (F : Filter (WeakDual ℝ H)) (x : H)
    (hF : F ≤ 𝓝 (weakRiesz H x)) :
    Tendsto (fun φ => weakRiesz H (rieszInverse H φ)) F (𝓝 (weakRiesz H x)) := by
  change Filter.map (fun φ => weakRiesz H (rieszInverse H φ)) F ≤ 𝓝 (weakRiesz H x)
  simpa only [weakRiesz_rieszInverse, Filter.map_id'] using hF

end Auxiliary.RayleighFilterTransport20261016

namespace InitialGap.PrincipalRayleighInfimum20261016
open PrincipalClosedGradient20261016 PrincipalGradientHilbertForm20261016
open PrincipalHilbertNonescape20261016 PrincipalRayleighRemainders20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016
open Auxiliary.HilbertWeakEnergy20261016 Auxiliary.HilbertRayleighRemainders20261016
open Auxiliary.RayleighFilterTransport20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Actual unit scalar mass in the kernel of a specified genuine CLM. -/
def unitConstraintSet (T : HilbertDomain N →L[ℝ] K) : Set (HilbertDomain N) :=
  {u | T u = 0 ∧ ‖scalarInclusion N u‖ ^ 2 = 1}

def energyValueSet (T : HilbertDomain N →L[ℝ] K) : Set ℝ :=
  (fun u => ‖gradientProjection N u‖ ^ 2) '' unitConstraintSet N T

/-- A genuine real infimum of the actual closed-gradient energy, not a supplied value. -/
def rayleighInfimum (T : HilbertDomain N →L[ℝ] K) : ℝ := sInf (energyValueSet N T)

lemma energyValueSet_bddBelow (T : HilbertDomain N →L[ℝ] K) :
    BddBelow (energyValueSet N T) := by
  refine ⟨0, ?_⟩
  rintro e ⟨u, hu, rfl⟩
  exact sq_nonneg _

lemma energyValueSet_nonempty (T : HilbertDomain N →L[ℝ] K)
    (hne : (unitConstraintSet N T).Nonempty) : (energyValueSet N T).Nonempty :=
  hne.image _

lemma rayleighInfimum_nonneg (T : HilbertDomain N →L[ℝ] K)
    (hne : (unitConstraintSet N T).Nonempty) : 0 ≤ rayleighInfimum N T := by
  apply le_csInf (energyValueSet_nonempty N T hne)
  rintro e ⟨u, hu, rfl⟩
  exact sq_nonneg _

lemma rayleighInfimum_le_energy (T : HilbertDomain N →L[ℝ] K)
    {u : HilbertDomain N} (hu : u ∈ unitConstraintSet N T) :
    rayleighInfimum N T ≤ ‖gradientProjection N u‖ ^ 2 :=
  csInf_le (energyValueSet_bddBelow N T) ⟨u, hu, rfl⟩

/-- The homogeneous Rayleigh lower bound is DERIVED by normalizing actual scalar mass. -/
theorem rayleighInfimum_mul_mass_le (T : HilbertDomain N →L[ℝ] K)
    (u : HilbertDomain N) (hu : T u = 0) :
    rayleighInfimum N T * ‖scalarInclusion N u‖ ^ 2 ≤ ‖gradientProjection N u‖ ^ 2 := by
  by_cases hr : ‖scalarInclusion N u‖ = 0
  · simp only [hr, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  · let r : ℝ := ‖scalarInclusion N u‖
    let v : HilbertDomain N := r⁻¹ • u
    have hr0 : r ≠ 0 := hr
    have ha : |r⁻¹| = r⁻¹ := abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))
    have hv : v ∈ unitConstraintSet N T := by
      constructor
      · dsimp [v]
        rw [map_smul, hu, smul_zero]
      · dsimp [v]
        rw [map_smul, norm_smul, Real.norm_eq_abs, ha]
        change (r⁻¹ * r) ^ 2 = 1
        rw [inv_mul_cancel₀ hr0, one_pow]
    have hg : ‖gradientProjection N v‖ ^ 2 = r⁻¹ ^ 2 * ‖gradientProjection N u‖ ^ 2 := by
      dsimp [v]
      rw [map_smul, norm_smul, Real.norm_eq_abs, ha]
      ring
    have h := mul_le_mul_of_nonneg_right (rayleighInfimum_le_energy N T hv) (sq_nonneg r)
    rw [hg] at h
    have hc : (r⁻¹ ^ 2 * ‖gradientProjection N u‖ ^ 2) * r ^ 2 =
        ‖gradientProjection N u‖ ^ 2 := by
      calc
        (r⁻¹ ^ 2 * ‖gradientProjection N u‖ ^ 2) * r ^ 2 =
            ‖gradientProjection N u‖ ^ 2 * (r⁻¹ * r) ^ 2 := by ring
        _ = ‖gradientProjection N u‖ ^ 2 := by
          rw [inv_mul_cancel₀ hr0, one_pow, mul_one]
    simpa only [hc] using h

/-- Construct actual unit-mass minimizing vectors from the real infimum.
The bound comes from the actual Hilbert graph norm, not a boundedness certificate. -/
theorem exists_minimizing_sequence (T : HilbertDomain N →L[ℝ] K)
    (hne : (unitConstraintSet N T).Nonempty) :
    ∃ u : ℕ → HilbertDomain N,
      (∀ n, u n ∈ unitConstraintSet N T) ∧
      Tendsto (fun n => ‖gradientProjection N (u n)‖ ^ 2) atTop (𝓝 (rayleighInfimum N T)) ∧
      ∀ n, u n ∈ Metric.closedBall 0 (rayleighInfimum N T + 3) := by
  have hex : ∀ n : ℕ, ∃ u ∈ unitConstraintSet N T,
      ‖gradientProjection N u‖ ^ 2 < rayleighInfimum N T + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨e, ⟨u, hu, rfl⟩, he⟩ :=
      exists_lt_of_csInf_lt (energyValueSet_nonempty N T hne)
        (show rayleighInfimum N T < rayleighInfimum N T + 1 / ((n : ℝ) + 1) by linarith)
    exact ⟨u, hu, he⟩
  choose u hu hupper using hex
  have hlower : ∀ n, rayleighInfimum N T ≤ ‖gradientProjection N (u n)‖ ^ 2 :=
    fun n => rayleighInfimum_le_energy N T (hu n)
  have hlim : Tendsto (fun n => ‖gradientProjection N (u n)‖ ^ 2) atTop
      (𝓝 (rayleighInfimum N T)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => rayleighInfimum N T + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (rayleighInfimum N T)) from by
          simpa only [add_zero] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => rayleighInfimum N T) atTop
              (𝓝 (rayleighInfimum N T))).add tendsto_one_div_add_atTop_nhds_zero_nat)
    · exact hlower
    · exact fun n => le_of_lt (hupper n)
  refine ⟨u, hu, hlim, ?_⟩
  intro n
  rw [Metric.mem_closedBall, dist_zero_right]
  have hgraph : ‖u n‖ ^ 2 = 1 + ‖gradientProjection N (u n)‖ ^ 2 := by
    calc
      ‖u n‖ ^ 2 = inner ℝ (u n) (u n) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (scalarInclusion N (u n)) (scalarInclusion N (u n)) +
          inner ℝ (gradientProjection N (u n)) (gradientProjection N (u n)) :=
        inner_eq_scalar_add_energy N (u n) (u n)
      _ = 1 + ‖gradientProjection N (u n)‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (hu n).2]
  have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    simpa only [one_mul] using (show (1 : ℝ) ≤ (n : ℝ) + 1 by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hnonneg := rayleighInfimum_nonneg N T hne
  have hn := norm_nonneg (u n)
  nlinarith [hupper n]

/-- Norm retention for the ACTUAL infimum. The deficit and the Rayleigh lower bound
are both derived internally, and the actual linear constraint passes to the limit. -/
theorem actual_infimum_retention [CompleteSpace K] {ι : Type*} (T : HilbertDomain N →L[ℝ] K)
    (Y : ℝ) (hY : 1 ≤ Y) (l : Filter ι) [NeBot l]
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (hlam : rayleighInfimum N T < 1 / 8)
    (hweak : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x)))
    (hmass : Tendsto (fun i => ‖scalarInclusion N (u i)‖ ^ 2) l (𝓝 1))
    (henergy : Tendsto (fun i => ‖gradientProjection N (u i)‖ ^ 2) l
      (𝓝 (rayleighInfimum N T)))
    (hconstraint : ∀ᶠ i in l, T (u i) = 0)
    (hcore : Tendsto (fun i => coreRestriction N Y (scalarInclusion N (u i))) l
      (𝓝 (coreRestriction N Y (scalarInclusion N x)))) :
    x ∈ unitConstraintSet N T ∧ ‖gradientProjection N x‖ ^ 2 = rayleighInfimum N T := by
  have hx : T x = 0 := mapFiber_of_weak_tendsto T 0 l u x hweak hconstraint
  have hm := mapNormSq_le_of_weak_tendsto (scalarInclusion N) l u x 1 hweak hmass
  have hr := rayleighInfimum_mul_mass_le N T x hx
  have hd := actual_nonescape_deficit N Y hY l u x (rayleighInfimum N T)
    hweak hmass henergy hcore
  obtain ⟨hunit, he⟩ := norm_retention_arithmetic
    (‖scalarInclusion N x‖ ^ 2) (‖gradientProjection N x‖ ^ 2)
    (rayleighInfimum N T) hm hr hd hlam
  exact ⟨⟨hx, hunit⟩, he⟩

end InitialGap.PrincipalRayleighInfimum20261016
