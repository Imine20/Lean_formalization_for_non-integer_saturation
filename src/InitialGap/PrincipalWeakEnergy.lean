import InitialGap.PrincipalWeakContinuity

noncomputable section
open Filter Topology

namespace Auxiliary.HilbertWeakEnergy20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Norm squared is weakly lower semicontinuous for the genuine image of a CLM. -/
theorem mapNormSq_lowerSemicontinuous (T : H →L[ℝ] K) :
    LowerSemicontinuous (fun φ : WeakDual ℝ H => ‖T (rieszInverse H φ)‖ ^ 2) := by
  have hc : Continuous (fun r : ℝ => (max r 0) ^ 2) :=
    (continuous_id.max continuous_const).pow 2
  have hm : Monotone (fun r : ℝ => (max r 0) ^ 2) := by
    intro a b hab
    have ha : 0 ≤ max a 0 := le_max_right _ _
    have hb : 0 ≤ max b 0 := le_max_right _ _
    have hh : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg ha hb)]
  simpa only [Function.comp_def, max_eq_left (norm_nonneg _)] using
    hc.comp_lowerSemicontinuous (mapNorm_lowerSemicontinuous T) hm

/-- One argument is FIXED. Joint weak continuity of the inner product is not asserted. -/
theorem mapInner_continuous (T : H →L[ℝ] K) (y : K) :
    Continuous (fun φ : WeakDual ℝ H => inner ℝ (T (rieszInverse H φ)) y) := by
  have heq : (fun φ : WeakDual ℝ H => inner ℝ (T (rieszInverse H φ)) y) =
      (fun φ => weakMap T φ y) := by
    funext φ
    obtain ⟨x, rfl⟩ := weakRiesz_surjective H φ
    simp only [rieszInverse_weakRiesz, weakMap_weakRiesz, weakRiesz_apply]
  rw [heq]
  exact (WeakDual.eval_continuous y).comp (weakMap_continuous T)

theorem mapInner_tendsto {ι : Type*} (T : H →L[ℝ] K) (y : K)
    (l : Filter ι) (u : ι → H) (x : H)
    (h : Tendsto (fun i => weakRiesz H (u i)) l (𝓝 (weakRiesz H x))) :
    Tendsto (fun i => inner ℝ (T (u i)) y) l (𝓝 (inner ℝ (T x) y)) := by
  simpa only [Function.comp_def, rieszInverse_weakRiesz] using
    ((mapInner_continuous T y).tendsto (weakRiesz H x)).comp h

/-- The actual affine linear constraint is weakly closed; no closure certificate is supplied. -/
theorem mapFiber_isClosed (T : H →L[ℝ] K) (y : K) :
    IsClosed {φ : WeakDual ℝ H | T (rieszInverse H φ) = y} := by
  have heq : {φ : WeakDual ℝ H | T (rieszInverse H φ) = y} =
      (weakMap T) ⁻¹' {weakRiesz K y} := by
    ext φ
    obtain ⟨x, rfl⟩ := weakRiesz_surjective H φ
    simp only [Set.mem_setOf_eq, rieszInverse_weakRiesz, Set.mem_preimage,
      Set.mem_singleton_iff, weakMap_weakRiesz]
    exact (weakRiesz_injective K).eq_iff.symm
  rw [heq]
  exact isClosed_singleton.preimage (weakMap_continuous T)

theorem mapKernel_isClosed (T : H →L[ℝ] K) :
    IsClosed {φ : WeakDual ℝ H | T (rieszInverse H φ) = 0} :=
  mapFiber_isClosed T 0

/-- Every nontrivial weakly convergent filter preserves an eventual actual linear constraint. -/
theorem mapFiber_of_weak_tendsto {ι : Type*} (T : H →L[ℝ] K) (y : K)
    (l : Filter ι) [NeBot l] (u : ι → H) (x : H)
    (h : Tendsto (fun i => weakRiesz H (u i)) l (𝓝 (weakRiesz H x)))
    (hc : ∀ᶠ i in l, T (u i) = y) : T x = y := by
  have hm : ∀ᶠ i in l, weakRiesz H (u i) ∈
      {φ : WeakDual ℝ H | T (rieszInverse H φ) = y} := by
    simpa only [Set.mem_setOf_eq, rieszInverse_weakRiesz] using hc
  have hf := (mapFiber_isClosed T y).mem_of_tendsto h hm
  simpa only [Set.mem_setOf_eq, rieszInverse_weakRiesz] using hf

/-- Pure arithmetic used in norm-retention arguments; no minimizer existence is implied. -/
theorem norm_retention_arithmetic (m E lam : ℝ)
    (hm : m ≤ 1) (hE : lam * m ≤ E)
    (hdeficit : 1 - m ≤ 8 * (lam - E)) (hlam : lam < 1 / 8) :
    m = 1 ∧ E = lam := by
  have hc : 0 < 1 - 8 * lam := by linarith
  have hn : 0 ≤ 1 - m := by linarith
  have hp : (1 - 8 * lam) * (1 - m) ≤ 0 := by nlinarith
  have hz : (1 - 8 * lam) * (1 - m) = 0 :=
    le_antisymm hp (mul_nonneg (le_of_lt hc) hn)
  have hm' : 1 - m = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hc)
  constructor
  · linarith
  · nlinarith

end Auxiliary.HilbertWeakEnergy20261016

namespace InitialGap.PrincipalWeakEnergy20261016
open PrincipalGradientHilbertForm20261016 PrincipalClosedGradient20261016
open Auxiliary.HilbertWeakCompactness20261016 Auxiliary.HilbertWeakContinuity20261016
open Auxiliary.HilbertWeakEnergy20261016

variable (N : ℕ) [NeZero N] [Fact (3 ≤ N)]

/-- The actual scalar mass on the actual weak Riesz model of HG. -/
def weakScalarMass (φ : WeakDual ℝ (HilbertDomain N)) : ℝ :=
  ‖scalarInclusion N (rieszInverse (HilbertDomain N) φ)‖ ^ 2

/-- The actual closed gradient energy, not a supplied weak-energy functional. -/
def weakEnergy (φ : WeakDual ℝ (HilbertDomain N)) : ℝ :=
  ‖gradientProjection N (rieszInverse (HilbertDomain N) φ)‖ ^ 2

@[simp] theorem weakScalarMass_weakRiesz (x : HilbertDomain N) :
    weakScalarMass N (weakRiesz (HilbertDomain N) x) = ‖scalarInclusion N x‖ ^ 2 := by
  simp only [weakScalarMass, rieszInverse_weakRiesz]

@[simp] theorem weakEnergy_weakRiesz (x : HilbertDomain N) :
    weakEnergy N (weakRiesz (HilbertDomain N) x) = energyBilinear N x x := by
  simp only [weakEnergy, rieszInverse_weakRiesz]
  change ‖gradientProjection N x‖ ^ 2 = inner ℝ (gradientProjection N x) (gradientProjection N x)
  exact (real_inner_self_eq_norm_sq _).symm

theorem weakScalarMass_lowerSemicontinuous : LowerSemicontinuous (weakScalarMass N) :=
  mapNormSq_lowerSemicontinuous (scalarInclusion N)

theorem weakEnergy_lowerSemicontinuous : LowerSemicontinuous (weakEnergy N) :=
  mapNormSq_lowerSemicontinuous (gradientProjection N)

theorem weakEnergy_sublevel_isClosed (r : ℝ) :
    IsClosed {φ : WeakDual ℝ (HilbertDomain N) | weakEnergy N φ ≤ r} :=
  (lowerSemicontinuous_iff_isClosed_preimage.mp (weakEnergy_lowerSemicontinuous N)) r

theorem scalarInner_continuous (y : ScalarL2 N) :
    Continuous (fun φ : WeakDual ℝ (HilbertDomain N) =>
      inner ℝ (scalarInclusion N (rieszInverse (HilbertDomain N) φ)) y) :=
  mapInner_continuous (scalarInclusion N) y

theorem gradientInner_continuous (y : VectorL2 N) :
    Continuous (fun φ : WeakDual ℝ (HilbertDomain N) =>
      inner ℝ (gradientProjection N (rieszInverse (HilbertDomain N) φ)) y) :=
  mapInner_continuous (gradientProjection N) y

theorem energyBilinear_fixed_continuous (y : HilbertDomain N) :
    Continuous (fun φ : WeakDual ℝ (HilbertDomain N) =>
      energyBilinear N (rieszInverse (HilbertDomain N) φ) y) :=
  gradientInner_continuous N (gradientProjection N y)

theorem scalarInner_weak_tendsto {ι : Type*} (y : ScalarL2 N) (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (h : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x))) :
    Tendsto (fun i => inner ℝ (scalarInclusion N (u i)) y) l
      (𝓝 (inner ℝ (scalarInclusion N x) y)) :=
  mapInner_tendsto (scalarInclusion N) y l u x h

theorem gradientInner_weak_tendsto {ι : Type*} (y : VectorL2 N) (l : Filter ι)
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (h : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x))) :
    Tendsto (fun i => inner ℝ (gradientProjection N (u i)) y) l
      (𝓝 (inner ℝ (gradientProjection N x) y)) :=
  mapInner_tendsto (gradientProjection N) y l u x h

theorem weakEnergy_le_of_weak_tendsto {ι : Type*} (r : ℝ) (l : Filter ι) [NeBot l]
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (h : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x)))
    (hE : ∀ᶠ i in l, energyBilinear N (u i) (u i) ≤ r) :
    energyBilinear N x x ≤ r := by
  have hm : ∀ᶠ i in l, weakRiesz (HilbertDomain N) (u i) ∈
      {φ : WeakDual ℝ (HilbertDomain N) | weakEnergy N φ ≤ r} := by
    simpa only [Set.mem_setOf_eq, weakEnergy_weakRiesz] using hE
  have hf := (weakEnergy_sublevel_isClosed N r).mem_of_tendsto h hm
  simpa only [Set.mem_setOf_eq, weakEnergy_weakRiesz] using hf

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Natural actual-HG affine linear constraints are weakly closed, not certified closed. -/
theorem linearConstraint_weak_isClosed (T : HilbertDomain N →L[ℝ] K) (y : K) :
    IsClosed {φ : WeakDual ℝ (HilbertDomain N) | T (rieszInverse (HilbertDomain N) φ) = y} :=
  mapFiber_isClosed T y

theorem linearKernel_weak_isClosed (T : HilbertDomain N →L[ℝ] K) :
    IsClosed {φ : WeakDual ℝ (HilbertDomain N) | T (rieszInverse (HilbertDomain N) φ) = 0} :=
  mapKernel_isClosed T

theorem linearConstraint_of_weak_tendsto {ι : Type*}
    (T : HilbertDomain N →L[ℝ] K) (y : K) (l : Filter ι) [NeBot l]
    (u : ι → HilbertDomain N) (x : HilbertDomain N)
    (h : Tendsto (fun i => weakRiesz (HilbertDomain N) (u i)) l
      (𝓝 (weakRiesz (HilbertDomain N) x)))
    (hc : ∀ᶠ i in l, T (u i) = y) : T x = y :=
  mapFiber_of_weak_tendsto T y l u x h hc

end InitialGap.PrincipalWeakEnergy20261016
