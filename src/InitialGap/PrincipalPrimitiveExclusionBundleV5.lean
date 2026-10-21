import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import InitialGap.ActualOriginalWeakFamilyFinalFixedParameterV1
import ConductorTower20261016.Reduction
import InitialGap.QuotientArea
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import InitialGap.PrincipalWeakConductorL2Family
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/- Source component: PrincipalHighBranchV1; see component pins. -/

noncomputable section
namespace InitialGap.PrincipalHighBranch20261016

/-- The chosen principal parameter, including the zero eigenvalue. -/
def principalParameter (lam : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * lam)) / 2

theorem principalParameter_spec {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1/8) :
    0 < principalParameter lam ∧ (1/2 : ℝ) ≤ principalParameter lam ∧
      principalParameter lam ≤ 1 ∧
      principalParameter lam * (1 - principalParameter lam) = lam := by
  have hd : 0 ≤ 1 - 4 * lam := by linarith
  have hq := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (1 - 4 * lam)
  have hu : Real.sqrt (1 - 4 * lam) ≤ 1 := by nlinarith
  dsimp [principalParameter]
  exact ⟨by linarith, by linarith, by linarith, by nlinarith⟩

theorem principalParameter_zero : principalParameter 0 = 1 := by
  norm_num [principalParameter]

theorem principalParameter_seven_eighths {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1/16) :
    (7/8 : ℝ) ≤ principalParameter lam := by
  obtain ⟨_, hs, _, he⟩ := principalParameter_spec h0 (by linarith : lam < 1/8)
  by_contra h
  have hu : principalParameter lam ≤ (7/8 : ℝ) := le_of_lt (lt_of_not_ge h)
  have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  nlinarith

#print axioms principalParameter_spec
#print axioms principalParameter_zero
#print axioms principalParameter_seven_eighths
end InitialGap.PrincipalHighBranch20261016

end

/- Source component: PrincipalHighWeakPretraceV1; see component pins. -/

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups Topology
noncomputable section
namespace InitialGap.PrincipalHighBranch20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open SphericalMultiplier20261016 CompactContinuation20261016 FinitePretrace20261016

/-- Original arbitrary weak families at the explicitly chosen HIGH parameter.
All constants precede every level, eigenvalue, radius and family. -/
theorem exists_uniform_principal_original_weak_arithmetic_pretrace :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) [NeZero N] [Fact (3 ≤ N)],
      ∀ {ι : Type} (t : Finset ι) {lam R : ℝ},
      0 ≤ lam → lam ≤ 1/16 → 0 ≤ R → ∀ v : ι → HilbertDomain N,
      Orthonormal ℝ (fun i => scalarInclusion N (v i)) →
      (∀ i (y : HilbertDomain N), energyBilinear N (v i) y =
        lam * inner ℝ (scalarInclusion N (v i)) (scalarInclusion N y)) →
      (1/2 : ℝ) ≤ principalParameter lam ∧ (7/8 : ℝ) ≤ principalParameter lam ∧
      principalParameter lam ≤ 1 ∧
      principalParameter lam * (1-principalParameter lam) = lam ∧
      ENNReal.ofReal ((t.card : ℝ)*c*(cutoffTransform R (principalParameter lam))^2) ≤
        (1/2 : ℝ≥0∞)*Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma N)*
          halfPlaneArea (compactBase D)*
          ENNReal.ofReal (C*((R+1)+(R+1)^(2+(1/24:ℝ))/(N:ℝ)^3+
            (R+1)^(1+(1/24:ℝ))/(N:ℝ))) := by
  obtain ⟨D, hD, hm⟩ := exists_uniform_original_weak_fixed_parameter_finite_arithmetic_pretrace
  obtain ⟨c, hc, hb⟩ := hm (1/16) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hu⟩ := hb (1/24) (by norm_num)
  refine ⟨D, hD, c, hc, C, hC, ?_⟩
  intro N _ _ ι t lam R hlam hlow hR v hon hw
  obtain ⟨hs0, hshalf, hs1, he⟩ := principalParameter_spec hlam (by linarith)
  refine ⟨hshalf, principalParameter_seven_eighths hlam hlow, hs1, he, ?_⟩
  apply hu N t hs0.le hs1 hR (by rw [he]; exact hlow) v hon
  intro i y
  rw [he]
  exact hw i y

#print axioms exists_uniform_principal_original_weak_arithmetic_pretrace
end InitialGap.PrincipalHighBranch20261016

end

/- Source component: PrincipalPrimePowerIndexV3; see component pins. -/

open scoped MatrixGroups
noncomputable section
namespace InitialGap.PrincipalHighBranch20261016
open Matrix FractionalDimension.PrimePowerSL2Count

/-- A size bridge using the already counted principal mod-three kernel.
No finite orbit count is repeated. -/
theorem primePower_group_card (u : ℕ) :
    Nat.card (SL(2, ZMod (3^(u+1)))) = 24 * 3^(3*u) := by
  let f := SpecialLinearGroup.map (n := Fin 2) (reduction u)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨B, hB⟩ := ConductorTower20261016.Mod3Transversal.mod3_surjective g
    refine ⟨SpecialLinearGroup.map (Int.castRingHom (ZMod (3^(u+1)))) B, ?_⟩
    rw [← hB]
    ext i j
    simp [f, reduction, ConductorTower20261016.Mod3Transversal.mod3,
      SpecialLinearGroup.map_apply_coe]
  have hc := (H u).card_mul_index
  change Nat.card (H u) * f.ker.index = _ at hc
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf] at hc
  rw [card_H] at hc
  rw [Nat.card_congr (Subgroup.topEquiv :
    (⊤ : Subgroup SL(2, ZMod 3)) ≃* SL(2, ZMod 3)).toEquiv,
    Nat.card_eq_fintype_card, ConductorTower20261016.Mod3Transversal.card_Mod3SL2] at hc
  simpa only [mul_comm] using hc.symm

/-- Exact cubic bound for the original FULL integral congruence quotient. -/
theorem principal_primePower_index_cubic (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (AnalyticDensity20261016.IntegralGroup ⧸
      CongruenceSubgroup.Gamma (3^n)) ≤ (3^n)^3 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let f := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod (3^(u+1))))
  have hf : Function.Surjective f := ConductorTower20261016.integral_lift (u+1)
  have hg : CongruenceSubgroup.Gamma (3^(u+1)) = f.ker := rfl
  have he : Fintype.card (AnalyticDensity20261016.IntegralGroup ⧸
      CongruenceSubgroup.Gamma (3^(u+1))) = Nat.card (SL(2, ZMod (3^(u+1)))) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hg,
      Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf]
    exact Nat.card_congr (Subgroup.topEquiv :
      (⊤ : Subgroup SL(2, ZMod (3^(u+1)))) ≃* SL(2, ZMod (3^(u+1)))).toEquiv
  rw [he, primePower_group_card]
  have hp : (3^(u+1))^3 = 27 * 3^(3*u) := by
    rw [pow_succ 3 u, mul_pow, ← pow_mul, Nat.mul_comm u 3]
    ring
  rw [hp]
  omega

#print axioms primePower_group_card
#print axioms principal_primePower_index_cubic
end InitialGap.PrincipalHighBranch20261016

end

/- Source component: PrincipalDensityTailParentV1; see component pins. -/

/-! Elementary exponent arithmetic only. No spectral, index, multiplier, or
analytic estimate is an input to any theorem in this module. -/
open Filter Topology
namespace FractionalDimension.QuantitativeDensity

/-- Small quadratic parameter on the upper branch forces a strict margin. -/
theorem seven_eighths_lt_of_small_quadratic (s lam : ℝ)
    (hs : (1/2 : ℝ) ≤ s) (_hs1 : s ≤ 1)
    (hlam : lam = s * (1-s)) (_hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1/16) :
    (7/8 : ℝ) < s := by
  by_contra h
  have hsu : s ≤ (7/8 : ℝ) := le_of_not_gt h
  have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hsu)
  nlinarith

/-- The three exponents have explicit uniform negative margins. -/
theorem exponent_margins (s : ℝ) (hs : (7/8 : ℝ) ≤ s) :
    5-6*s ≤ (-1/4 : ℝ) ∧
    5+1/8-6*s ≤ (-1/8 : ℝ) ∧
    4+1/8-6*s ≤ (-9/8 : ℝ) := by
  constructor
  · linarith
  constructor <;> linarith

/-- All three powers admit one bound, uniformly for every upper-branch s. -/
theorem three_powers_le (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : (7/8 : ℝ) ≤ s) :
    (N : ℝ)^(5-6*s) + (N : ℝ)^(5+1/8-6*s) + (N : ℝ)^(4+1/8-6*s) ≤
      3 * (N : ℝ)^(-1/8 : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h1,h2,h3⟩ := exponent_margins s hs
  have hp1 := Real.rpow_le_rpow_of_exponent_le hn (show 5-6*s ≤ (-1/8 : ℝ) by linarith)
  have hp2 := Real.rpow_le_rpow_of_exponent_le hn h2
  have hp3 := Real.rpow_le_rpow_of_exponent_le hn (show 4+1/8-6*s ≤ (-1/8 : ℝ) by linarith)
  linarith

/-- The threshold is chosen before both N and s; C may be zero. -/
theorem uniform_density_tail (C : ℝ) (hC : 0 ≤ C) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ s : ℝ, (7/8 : ℝ) ≤ s →
      C * ((N : ℝ)^(5-6*s) + (N : ℝ)^(5+1/8-6*s) +
        (N : ℝ)^(4+1/8-6*s)) < (1/324 : ℝ) := by
  have hp : Tendsto (fun N : ℕ => (N : ℝ)^(-1/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).comp
        tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (3*C) * (N : ℝ)^(-1/8 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hp
  have he : ∀ᶠ N : ℕ in atTop, (3*C)*(N : ℝ)^(-1/8 : ℝ) < (1/324 : ℝ) :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/324))
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp he
  refine ⟨max 1 N0, le_max_left _ _, ?_⟩
  intro N hN s hs
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  calc
    C * ((N : ℝ)^(5-6*s) + (N : ℝ)^(5+1/8-6*s) + (N : ℝ)^(4+1/8-6*s))
      ≤ C * (3*(N : ℝ)^(-1/8 : ℝ)) :=
        mul_le_mul_of_nonneg_left (three_powers_le N hN1 s hs) hC
    _ = (3*C)*(N : ℝ)^(-1/8 : ℝ) := by ring
    _ < 1/324 := hN0 N ((le_max_right _ _).trans hN)

/-- Exact R=x^3, epsilon=1/24 arithmetic for positive real x. No R+1 replacement. -/
theorem cubic_substitution (x s : ℝ) (hx : 0 < x) :
    x^2 * (x^3)^(1-2*s) = x^(5-6*s) ∧
    x^(-1 : ℝ) * (x^3)^(2+1/24-2*s) = x^(5+1/8-6*s) ∧
    x * (x^3)^(1+1/24-2*s) = x^(4+1/8-6*s) := by
  have hc (p : ℝ) : (x^3)^p = x^(3*p) := by
    simpa only [Real.rpow_ofNat] using (Real.rpow_mul hx.le (3 : ℝ) p).symm
  constructor
  · rw [hc, ← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    congr 1
    ring
  constructor
  · rw [hc, ← Real.rpow_add hx]
    congr 1
    ring
  · calc
      x * (x^3)^(1+1/24-2*s) = x^(1 : ℝ) * x^(3*(1+1/24-2*s)) := by
        rw [hc, Real.rpow_one]
      _ = x^(1+3*(1+1/24-2*s)) := (Real.rpow_add hx _ _).symm
      _ = x^(4+1/8-6*s) := by congr 1; ring


/-- Explicit R+1 absorption for the required nonnegative exponents. -/
theorem rplus_one_rpow_le (R p : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp3 : p ≤ 3) :
    (R+1)^p ≤ 8*R^p := by
  have hR0 : 0 ≤ R := by linarith
  calc
    (R+1)^p ≤ (2*R)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp0
    _ = (2 : ℝ)^p * R^p := Real.mul_rpow (by norm_num) hR0
    _ ≤ (2 : ℝ)^(3 : ℝ) * R^p := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp3)
      (Real.rpow_nonneg hR0 p)
    _ = 8*R^p := by norm_num

/-- Dividing the explicit absorption bound by a genuine positive real power. -/
theorem rplus_one_ratio_le (R p s : ℝ) (hR : 1 ≤ R) (hp0 : 0 ≤ p) (hp3 : p ≤ 3) :
    (R+1)^p / R^(2*s) ≤ 8*R^(p-2*s) := by
  have hRpos : 0 < R := by linarith
  calc
    (R+1)^p / R^(2*s) ≤ (8*R^p) / R^(2*s) :=
      div_le_div_of_nonneg_right (rplus_one_rpow_le R p hR hp0 hp3)
        (Real.rpow_nonneg hRpos.le _)
    _ = 8*R^(p-2*s) := by rw [Real.rpow_sub hRpos]; ring

/-- Exact R+1 density expression after R=x^3, epsilon=1/24, for EVERY real s. -/
theorem cubic_rplus_expression_le (x s : ℝ) (hx : 1 ≤ x) :
    x^2*(x^3+1)/(x^3)^(2*s) +
      x^(-1 : ℝ)*(x^3+1)^(2+1/24 : ℝ)/(x^3)^(2*s) +
      x*(x^3+1)^(1+1/24 : ℝ)/(x^3)^(2*s) ≤
    8*(x^(5-6*s) + x^(5+1/8-6*s) + x^(4+1/8-6*s)) := by
  have hxpos : 0 < x := by linarith
  have hx3 : (1 : ℝ) ≤ x^3 := one_le_pow₀ hx
  obtain ⟨e1,e2,e3⟩ := cubic_substitution x s hxpos
  have hr1 := rplus_one_ratio_le (x^3) 1 s hx3 (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hr1
  have hr2 := rplus_one_ratio_le (x^3) (2+1/24) s hx3 (by norm_num) (by norm_num)
  have hr3 := rplus_one_ratio_le (x^3) (1+1/24) s hx3 (by norm_num) (by norm_num)
  have h1 : x^2*(x^3+1)/(x^3)^(2*s) ≤ 8*x^(5-6*s) := by
    calc
      _ = x^2*((x^3+1)/(x^3)^(2*s)) := by ring
      _ ≤ x^2*(8*(x^3)^(1-2*s)) := mul_le_mul_of_nonneg_left hr1 (sq_nonneg x)
      _ = 8*(x^2*(x^3)^(1-2*s)) := by ring
      _ = 8*x^(5-6*s) := by rw [e1]
  have h2 : x^(-1 : ℝ)*(x^3+1)^(2+1/24 : ℝ)/(x^3)^(2*s) ≤
      8*x^(5+1/8-6*s) := by
    calc
      _ = x^(-1 : ℝ)*((x^3+1)^(2+1/24 : ℝ)/(x^3)^(2*s)) := by ring
      _ ≤ x^(-1 : ℝ)*(8*(x^3)^(2+1/24-2*s)) :=
        mul_le_mul_of_nonneg_left hr2 (Real.rpow_nonneg hxpos.le _)
      _ = 8*(x^(-1 : ℝ)*(x^3)^(2+1/24-2*s)) := by ring
      _ = 8*x^(5+1/8-6*s) := by rw [e2]
  have h3 : x*(x^3+1)^(1+1/24 : ℝ)/(x^3)^(2*s) ≤ 8*x^(4+1/8-6*s) := by
    calc
      _ = x*((x^3+1)^(1+1/24 : ℝ)/(x^3)^(2*s)) := by ring
      _ ≤ x*(8*(x^3)^(1+1/24-2*s)) := mul_le_mul_of_nonneg_left hr3 hxpos.le
      _ = 8*(x*(x^3)^(1+1/24-2*s)) := by ring
      _ = 8*x^(4+1/8-6*s) := by rw [e3]
  linarith

/-- Uniform tail for the ACTUAL R+1 expression, with one threshold before N AND s. -/
theorem uniform_rplus_density_tail (C : ℝ) (hC : 0 ≤ C) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ s : ℝ, (7/8 : ℝ) ≤ s →
      C*((N : ℝ)^2*((N : ℝ)^3+1)/((N : ℝ)^3)^(2*s) +
        (N : ℝ)^(-1 : ℝ)*((N : ℝ)^3+1)^(2+1/24 : ℝ)/((N : ℝ)^3)^(2*s) +
        (N : ℝ)*((N : ℝ)^3+1)^(1+1/24 : ℝ)/((N : ℝ)^3)^(2*s)) < (1/324 : ℝ) := by
  obtain ⟨N0,hN0,htail⟩ := uniform_density_tail (8*C) (by linarith)
  refine ⟨N0,hN0,?_⟩
  intro N hN s hs
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0.trans hN
  calc
    _ ≤ C*(8*((N : ℝ)^(5-6*s)+(N : ℝ)^(5+1/8-6*s)+(N : ℝ)^(4+1/8-6*s))) :=
      mul_le_mul_of_nonneg_left (cubic_rplus_expression_le (N : ℝ) s hN1) hC
    _ = (8*C)*((N : ℝ)^(5-6*s)+(N : ℝ)^(5+1/8-6*s)+(N : ℝ)^(4+1/8-6*s)) := by ring
    _ < 1/324 := htail N hN s hs

end FractionalDimension.QuantitativeDensity

/- Source component: PrincipalDensityAlgebraV4; see component pins. -/

noncomputable section
namespace InitialGap.PrincipalHighBranch20261016

def densityExpression (x s : ℝ) : ℝ :=
  x^2*(x^3+1)/(x^3)^(2*s) +
    x^(-1:ℝ)*(x^3+1)^(2+1/24:ℝ)/(x^3)^(2*s) +
    x*(x^3+1)^(1+1/24:ℝ)/(x^3)^(2*s)

def arithmeticExpression (x : ℝ) : ℝ :=
  (x^3+1)+(x^3+1)^(2+1/24:ℝ)/x^3+(x^3+1)^(1+1/24:ℝ)/x

/-- The exact real inequality used in the conductor contradiction. -/
theorem density_rank_bound (x s m c C T : ℝ) (hx : 0 < x)
    (hm : 0 ≤ m) (hc : 0 < c) (hs : (1/2:ℝ)*(x^3)^s ≤ T)
    (hpre : m*c*T^2 ≤ x^3*C*arithmeticExpression x) :
    m/x ≤ (4*C/c)*densityExpression x s := by
  have hxp : 0 < x^3 := by positivity
  have hP : 0 < (x^3)^(2*s) := Real.rpow_pos_of_pos hxp _
  have hpow : (x^3)^(2*s) = ((x^3)^s)^2 := by
    rw [show 2*s = s+s by ring, Real.rpow_add hxp, pow_two]
  have hsq : (x^3)^(2*s) ≤ 4*T^2 := by
    rw [hpow]
    have hsq0 := mul_self_le_mul_self
      (by positivity : 0 ≤ (1/2:ℝ)*(x^3)^s) hs
    nlinarith only [hsq0]
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ m*c by positivity)
  have hb : m*c*(x^3)^(2*s) ≤ 4*x^3*C*arithmeticExpression x := by
    nlinarith
  calc
    m/x = (m*c*(x^3)^(2*s))/(x*c*(x^3)^(2*s)) := by field_simp [hx.ne', hc.ne', hP.ne']
    _ ≤ (4*x^3*C*arithmeticExpression x)/(x*c*(x^3)^(2*s)) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = (4*C/c)*densityExpression x s := by
      unfold arithmeticExpression densityExpression
      rw [Real.rpow_neg_one]
      field_simp [hx.ne', hc.ne', hP.ne']
     

#print axioms density_rank_bound
end InitialGap.PrincipalHighBranch20261016

end

/- Source component: PrincipalPrimitiveExclusionV4; see component pins. -/

open MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups Topology
noncomputable section
namespace InitialGap.PrincipalHighBranch20261016
open AnalyticDensity20261016 PrincipalGradientHilbertForm20261016
open SphericalMultiplier20261016 CompactContinuation20261016
open PrincipalDeckHilbert20261016 PrincipalWeakL2OrthonormalFamily20261016
open Auxiliary.LowEigenspace20261016 FractionalDimension.QuantitativeDensity

/-- The actual original last-reduction action, on the original global weak space.
The redundant level typeclass is constructed from the natural bound n>=2. -/
def actualLastKernelFixed (n : ℕ) (hn : 2 ≤ n) (lam : ℝ) : Prop := by
  letI : Fact (3 ≤ 3^n) := ⟨by
    have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this⟩
  exact ∀ (u : weakEigenspace (3^n) lam) (A : IntegralGroup),
    A ∈ CongruenceSubgroup.Gamma (3^(n-1)) →
      hilbertDeckIsometry (3^n) A u = (u : HilbertDomain (3^n))

/-- Uniform exclusion of actual last-kernel movement throughout [0,1/16].
No analytic, pretrace, dimension, asymptotic or gap certificate is a premise. -/
theorem exists_uniform_high_conductor_low_eigenvalue_exclusion :
    ∃ (n0 : ℕ) (h0 : 2 ≤ n0), ∀ (n : ℕ) (hn : n0 ≤ n) (lam : ℝ),
      0 ≤ lam → lam ≤ 1/16 → actualLastKernelFixed n (h0.trans hn) lam := by
  obtain ⟨D, hD, c, hc, C, hC, hp⟩ :=
    exists_uniform_principal_original_weak_arithmetic_pretrace
  obtain ⟨N0, hN0, htail⟩ := uniform_rplus_density_tail (4*C/c) (by positivity)
  refine ⟨max 2 N0, le_max_left _ _, ?_⟩
  intro n hn lam hlam hlow
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  letI : Fact (3 ≤ 3^n) := ⟨by
    have : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this⟩
  change ∀ (u : weakEigenspace (3^n) lam) (A : IntegralGroup), _
  intro u A hA
  by_contra hmove
  obtain ⟨f, hon, hw, _, _, hrank⟩ :=
    exists_conductor_scalar_orthonormal_weak_family n lam hn2 hlam (by linarith)
      u A hA hmove
  let x : ℝ := (3^n : ℕ)
  let m : ℝ := Fintype.card (Fin (Module.finrank ℝ (weakEigenspace (3^n) lam)))
  let s := principalParameter lam
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (one_le_pow₀ (show 1 ≤ (3:ℕ) by decide) : 1 ≤ 3^n)
  have hR : 0 ≤ x^3 := by positivity
  obtain ⟨_, hs, _, _, hpre⟩ := hp (3^n)
    (Finset.univ : Finset (Fin (Module.finrank ℝ (weakEigenspace (3^n) lam))))
    hlam hlow hR f hon (fun i y => hw i y)
  have hsmall : ENNReal.ofReal (m*c*(cutoffTransform (x^3) s)^2) ≤
      (Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n)) : ℝ≥0∞) *
        ENNReal.ofReal (C*arithmeticExpression x) := by
    have ha := compactBase_area_le_two D
    have hu := mul_le_mul_left (mul_le_mul_right ha
      ((1/2:ℝ≥0∞)*Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n))))
      (ENNReal.ofReal (C*arithmeticExpression x))
    have hh : (1/2:ℝ≥0∞)*
        Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n))*2*
        ENNReal.ofReal (C*arithmeticExpression x) =
        Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n))*
        ENNReal.ofReal (C*arithmeticExpression x) := by
      calc
        _ = ((1/2:ℝ≥0∞)*2)*(Fintype.card
            (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n))*
              ENNReal.ofReal (C*arithmeticExpression x)) := by ac_rfl
        _ = _ := by
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [hh] at hu
    apply le_trans _ hu
    simpa only [Finset.card_univ, m, x, s, arithmeticExpression] using hpre
  have hB : 0 ≤ C*arithmeticExpression x := by
    unfold arithmeticExpression
    positivity
  have hfinite : (Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n)) : ℝ≥0∞)*
      ENNReal.ofReal (C*arithmeticExpression x) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono hfinite hsmall
  rw [ENNReal.toReal_ofReal (by dsimp [m]; positivity), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hB] at hr
  have hi : (Fintype.card (IntegralGroup ⧸ CongruenceSubgroup.Gamma (3^n)) : ℝ) ≤ x^3 := by
    dsimp [x]
    exact_mod_cast principal_primePower_index_cubic n (by omega)
  have hr' : m*c*(cutoffTransform (x^3) s)^2 ≤ x^3*C*arithmeticExpression x := by
    have hh := hr.trans (mul_le_mul_of_nonneg_right hi hB)
    simpa only [mul_assoc] using hh
  have hden := density_rank_bound x s m c C (cutoffTransform (x^3) s) hx
    (by dsimp [m]; positivity) hc
    (cutoffTransform_lower (one_le_pow₀ hx1) (by dsimp [s]; linarith [hs])) hr'
  have hnx : n ≤ 3^n := by
    have hh : ∀ k : ℕ, k ≤ 3^k := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ]
        have hpos : 0 < 3^k := by positivity
        omega
    exact hh n
  have hlevel : N0 ≤ 3^n := ((le_max_right _ _).trans hn).trans hnx
  have ht : (4*C/c)*densityExpression x s < (1/324:ℝ) :=
    htail (3^n) hlevel s hs
  have hrl : x ≤ 324*m := by
    dsimp [x, m]
    exact_mod_cast hrank
  have hlower : (1/324:ℝ) ≤ m/x := (le_div_iff₀ hx).mpr (by nlinarith)
  linarith

#print axioms exists_uniform_high_conductor_low_eigenvalue_exclusion
end InitialGap.PrincipalHighBranch20261016

end
