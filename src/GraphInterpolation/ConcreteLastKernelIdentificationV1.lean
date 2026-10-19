import GraphInterpolation.ConcreteEvenNewGraphGapV1
import GraphInterpolation.ConcreteNormLowerV1
import KernelAveraging20261016.ActualTowerProjection

/-!
# Actual congruence-image and original matrix last-kernel identification

SOURCE_NOT_COMPILED. The full integral quotient equivalence restricts to the
ACTUAL image of Gamma(3^n) and the kernel of the ACTUAL matrix reduction
SL2(ZMod(3^(n+1))) to SL2(ZMod(3^n)). Every representative and every right-translate
summand is retained. Exact subgroup cardinality and sum reindexing identify both
normalized averages, with no index2 or multiplicity change. The last theorem
specializes the preceding eventual central-even graph gap to the actual lastOld
projector. It does not perform all-level induction or normalized-energy conversion.
-/

namespace GraphInterpolation.ConcreteLastKernelIdentificationV1
open InitialGap.AnalyticDensity20261016
open InitialGap.PrincipalCongruenceWeakEigen20261016
open GraphInterpolation.ConcreteFirstLemmasV2 GraphInterpolation.ConcreteNormLowerV1
open GraphInterpolation.ConcreteFiniteAverageV1 GraphInterpolation.ConcreteEvenNewGraphGapV1
open ConductorTower20261016 FractionalDimension.ConductorRestriction
open KernelAveraging20261016.ActualTowerProjection
open scoped MatrixGroups BigOperators Classical
noncomputable section

private instance originalLevelNeZero (n : ℕ) : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
private instance originalLevelAtLeastThree (n : ℕ) : Fact (3 ≤ 3 ^ (n + 1)) :=
  ⟨le_self_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (Nat.succ_ne_zero n)⟩
local instance gammaNormal (N : ℕ) : (CongruenceSubgroup.Gamma N).Normal :=
  CongruenceSubgroup.Gamma_normal N

/-- Reuse the proved actual integral/matrix reduction commutative square. -/
theorem lastReduction_originalReduction (n : ℕ) (A : IntegralGroup) :
    lastReduction n (originalReduction n A) = integralReduction n A :=
  reduction_integral (Nat.le_succ n) A

/-- Membership is proved using the actual representative, not a subgroup-lift premise. -/
theorem congruenceImage_mem_iff_lastReduction (n : ℕ)
    (q : IntegralGroup ⧸ CongruenceSubgroup.Gamma (3 ^ (n + 1))) :
    q ∈ congruenceImage (3 ^ (n + 1)) (3 ^ n) ↔
      lastReduction n (originalQuotientEquiv n q) = 1 := by
  constructor
  · intro hq
    change ∃ A : IntegralGroup, A ∈ CongruenceSubgroup.Gamma (3 ^ n) ∧
      QuotientGroup.mk' (CongruenceSubgroup.Gamma (3 ^ (n + 1))) A = q at hq
    obtain ⟨A, hA, hq⟩ := hq
    change integralReduction n A = 1 at hA
    have he : originalQuotientEquiv n q = originalReduction n A := by
      rw [← hq]
      exact originalQuotientEquiv_mk n A
    calc
      _ = lastReduction n (originalReduction n A) := congrArg (lastReduction n) he
      _ = integralReduction n A := lastReduction_originalReduction n A
      _ = 1 := hA
  · intro hk
    change ∃ A : IntegralGroup, A ∈ CongruenceSubgroup.Gamma (3 ^ n) ∧
      QuotientGroup.mk' (CongruenceSubgroup.Gamma (3 ^ (n + 1))) A = q
    refine ⟨q.out, ?_, Quotient.out_eq q⟩
    change integralReduction n q.out = 1
    calc
      _ = lastReduction n (originalReduction n q.out) := (lastReduction_originalReduction n q.out).symm
      _ = lastReduction n (originalQuotientEquiv n q) :=
        congrArg (lastReduction n) (originalQuotientEquiv_out n q).symm
      _ = 1 := hk

/-- The actual subgroup image is EXACTLY the actual matrix last kernel. -/
theorem congruenceImage_map_eq_lastKernel (n : ℕ) :
    (congruenceImage (3 ^ (n + 1)) (3 ^ n)).map (originalQuotientEquiv n).toMonoidHom =
      (lastReduction n).ker := by
  ext x
  constructor
  · rintro ⟨q, hq, hqx⟩
    change lastReduction n x = 1
    rw [← hqx]
    exact (congruenceImage_mem_iff_lastReduction n q).mp hq
  · intro hx
    refine ⟨(originalQuotientEquiv n).symm x, ?_, (originalQuotientEquiv n).apply_symm_apply x⟩
    apply (congruenceImage_mem_iff_lastReduction n _).mpr
    rw [(originalQuotientEquiv n).apply_symm_apply]
    exact hx

/-- Restriction of the SAME full quotient equivalence, with no projective quotient. -/
def lastImageKernelEquiv (n : ℕ) :
    congruenceImage (3 ^ (n + 1)) (3 ^ n) ≃* (lastReduction n).ker :=
  ((originalQuotientEquiv n).subgroupMap (congruenceImage (3 ^ (n + 1)) (3 ^ n))).trans
    (MulEquiv.subgroupCongr (congruenceImage_map_eq_lastKernel n))

@[simp] theorem lastImageKernelEquiv_val (n : ℕ)
    (g : congruenceImage (3 ^ (n + 1)) (3 ^ n)) :
    (lastImageKernelEquiv n g : OriginalGroup n) = originalReduction n g.val.out := by
  change originalQuotientEquiv n g.val = originalReduction n g.val.out
  exact originalQuotientEquiv_out n g.val

/-- Actual finite enumerations have the SAME cardinality. -/
theorem congruenceImage_card_eq_lastKernel (n : ℕ) :
    Fintype.card (congruenceImage (3 ^ (n + 1)) (3 ^ n)) =
      Fintype.card (lastReduction n).ker :=
  Fintype.card_congr (lastImageKernelEquiv n).toEquiv

/-- Every actual representative reduction is included exactly once. -/
theorem sum_congruenceImage_eq_lastKernel (n : ℕ) (F : OriginalGroup n → ℝ) :
    (∑ g : congruenceImage (3 ^ (n + 1)) (3 ^ n), F (originalReduction n g.val.out)) =
      ∑ k : (lastReduction n).ker, F k.val := by
  have h := Equiv.sum_comp (lastImageKernelEquiv n).toEquiv
    (fun k : (lastReduction n).ker => F k.val)
  change (∑ g : congruenceImage (3 ^ (n + 1)) (3 ^ n), F (lastImageKernelEquiv n g).val) =
    ∑ k : (lastReduction n).ker, F k.val at h
  simpa only [lastImageKernelEquiv_val] using h

/-- EXACT normalized RIGHT averages, including their actual cardinal denominators. -/
theorem quotientDatumAverage_eq_lastOld (n : ℕ) (f : OriginalGroup n → ℝ) :
    quotientDatumAverage n (congruenceImage (3 ^ (n + 1)) (3 ^ n)) f = lastOld n f := by
  funext x
  rw [quotientDatumAverage_apply]
  change _ = (∑ k : (lastReduction n).ker, f (x * k.val)) /
    (Fintype.card (lastReduction n).ker : ℝ)
  rw [sum_congruenceImage_eq_lastKernel n (fun a => f (x * a)), congruenceImage_card_eq_lastKernel]
  ring

theorem quotientDatumAverage_zero_iff_lastOld (n : ℕ) (f : OriginalGroup n → ℝ) :
    quotientDatumAverage n (congruenceImage (3 ^ (n + 1)) (3 ^ n)) f = 0 ↔ lastOld n f = 0 := by
  rw [quotientDatumAverage_eq_lastOld]

/-- Actual matrix last-kernel data, still only the sufficiently high central-even new part. -/
theorem exists_uniform_high_even_lastOld_graph_gap :
    ∃ (n0 : ℕ), 2 ≤ n0 ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (n : ℕ), n0 ≤ n + 1 → ∀ f : G (n + 1) → ℝ,
        (∀ x, f (-x) = f x) → lastOld n f = 0 →
        κ * (∑ x : G (n + 1), (f x) ^ 2) ≤ rawEnergy (reducedList (n + 1)) f := by
  obtain ⟨n0, h0, κ, hκ, hgap⟩ := exists_uniform_high_even_congruenceImage_graph_gap
  refine ⟨n0, h0, κ, hκ, ?_⟩
  intro n hn f heven hzero
  exact hgap n hn f heven ((quotientDatumAverage_zero_iff_lastOld n f).mpr hzero)

end
end GraphInterpolation.ConcreteLastKernelIdentificationV1
