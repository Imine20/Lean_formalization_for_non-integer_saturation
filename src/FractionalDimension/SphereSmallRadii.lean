import FractionalDimension.BalancedSuffixCounting
import FractionalDimension.CarrierAhlfors

set_option backward.isDefEq.respectTransparency false

/-!
# Actual small-radius sphere bounds

The upper estimate applies the proved actual carrier-ball theorem. The lower
estimate uses the actual fine-suffix injection at k=m, and constructs an
actual neighboring cell when r=1. No sphere or ball-count premise is accepted.
-/
namespace FractionalDimension.CarrierGeometry

/-- Actual spheres inject into actual closed balls. -/
theorem actual_sphere_card_le_ball {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (r : ℕ) :
    Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} ≤
      (carrierBall encode c r).card := by
  classical
  let f : {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} →
      carrierBall encode c r := fun d =>
    ⟨d.val, (mem_carrierBall encode c d.val r).mpr (le_of_eq d.property)⟩
  have hf : Function.Injective f := by
    intro d e he
    apply Subtype.ext
    exact congrArg (fun z : carrierBall encode c r => (z.val : Cell H S.length)) he
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- All radii below 128 are controlled by the already proved actual ball
estimate. The scale input concerns explicit suffix products, not ball counts. -/
theorem actual_small_sphere_upper {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A : ℕ) (hb : 1 ≤ b) (hupper : ∀ j ∈ S.ratios, j ≤ A)
    (alpha U : ℝ) (ha : 0 ≤ alpha) (hU : 0 < U)
    (hscale : ∀ k, k ≤ S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha)
    (c : Cell H S.length) (r : ℕ) (hr : 1 ≤ r) (hsmall : r < 128) :
    ((Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r}):ℝ) ≤
      (128*((1+9*(b:ℝ)^(4*A+4))*U))*(r:ℝ)^(alpha+1) := by
  have hcard : ((Fintype.card {d : Cell H S.length //
      (cellGraph S.ratios encode).dist c d = r}):ℝ) ≤ (carrierBall encode c r).card := by
    exact_mod_cast actual_sphere_card_le_ball S encode c r
  have hball := carrierBall_power_upper S encode A hb hupper alpha U ha hU hscale c r hr
  have hrpos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr128 : (r:ℝ) ≤ 128 := by exact_mod_cast (show r ≤ 128 by omega)
  have hC : 0 ≤ (1+9*(b:ℝ)^(4*A+4))*U := by positivity
  have hp : 0 ≤ (r:ℝ)^(alpha+1) := Real.rpow_nonneg (by positivity) _
  have hpow : (r:ℝ)^(alpha+2) = (r:ℝ)^(alpha+1)*(r:ℝ) := by
    rw [show alpha+2 = (alpha+1)+1 by ring, Real.rpow_add hrpos, Real.rpow_one]
  calc
    _ ≤ ((1+9*(b:ℝ)^(4*A+4))*U)*(r:ℝ)^(alpha+2) := hcard.trans hball
    _ = ((1+9*(b:ℝ)^(4*A+4))*U)*((r:ℝ)^(alpha+1)*(r:ℝ)) := by rw [hpow]
    _ ≤ ((1+9*(b:ℝ)^(4*A+4))*U)*((r:ℝ)^(alpha+1)*128) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr128 hp) hC
    _ = _ := by ring

/-- An actual unit-distance neighbor at every root with room on one side.
Reflection selects the available side; all sheet digits stay unchanged. -/
theorem actual_sphere_one_nonempty {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (hside : 2 ≤ S.length) :
    Nonempty {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = 1} := by
  classical
  by_cases hx : c.x.val+1 < S.length
  · let d : Cell H S.length := ⟨c.sheet, ⟨c.x.val+1, hx⟩, c.y⟩
    have hdist : (cellGraph S.ratios encode).dist c d = 1 := by
      apply monotone_licensed_distance encode c.sheet c.sheet c.x.val c.y.val 1 0
        (by simpa only [SubdivisionData.length] using hx) c.y.isLt (by omega)
      intro i hi
      exact False.elim (hi rfl)
    exact ⟨d, hdist⟩
  · have hcx := c.x.isLt
    have hx0 : 0 < c.x.val := by omega
    have hcxProd : c.x.val < S.ratios.prod := c.x.isLt
    let d : Cell H S.length := ⟨c.sheet, ⟨c.x.val-1, by omega⟩, c.y⟩
    have hdist : (cellGraph S.ratios encode).dist d c = 1 := by
      have he : c.x.val-1+1 = c.x.val := by omega
      have hh := monotone_licensed_distance encode c.sheet c.sheet (c.x.val-1) c.y.val 1 0
        (by omega) c.y.isLt (by omega) (by intro i hi; exact False.elim (hi rfl))
      have hc : (⟨c.sheet, c.x, c.y⟩ : Cell H S.length) = c := by
        cases c
        rfl
      simpa only [d, he, Nat.add_zero, SubdivisionData.length, Fin.eta, hc] using hh
    exact ⟨d, by rw [SimpleGraph.dist_comm]; exact hdist⟩

/-- Uniform actual sphere lower count at every radius up to half the side.
For r>=2 this specializes the proved free-fine-suffix injection at k=m. -/
theorem actual_sphere_card_lower_one {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (r : ℕ) (hr : 1 ≤ r) (hhalf : r ≤ (S.length-1)/2) :
    r ≤ Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r} := by
  by_cases hr1 : r = 1
  · subst r
    have hside : 2 ≤ S.length := by omega
    letI : Nonempty {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = 1} :=
      actual_sphere_one_nonempty S encode c hside
    exact Fintype.card_pos_iff.mpr inferInstance
  · have htwo : 2 ≤ r := by omega
    have hspan : 2*suffixScale S.ratios S.ratios.length ≤ r := by simpa [suffixScale] using htwo
    have h := fineSphere_every_root_card_lower S encode c S.ratios.length r hhalf hspan
    simp only [Nat.sub_self, pow_zero, one_mul] at h
    omega

/-- The small-radius real-power lower estimate, including r=1. -/
theorem actual_small_sphere_lower {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (alpha : ℝ) (ha : 0 ≤ alpha) (c : Cell H S.length) (r : ℕ)
    (hr : 1 ≤ r) (hsmall : r < 128) (hhalf : r ≤ (S.length-1)/2) :
    (1/(128:ℝ)^alpha)*(r:ℝ)^(alpha+1) ≤
      ((Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r}):ℝ) := by
  have hcard : (r:ℝ) ≤ ((Fintype.card {d : Cell H S.length //
      (cellGraph S.ratios encode).dist c d = r}):ℝ) := by
    exact_mod_cast actual_sphere_card_lower_one S encode c r hr hhalf
  have hrpos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr128 : (r:ℝ) ≤ 128 := by exact_mod_cast (show r ≤ 128 by omega)
  have hpow : (r:ℝ)^alpha ≤ (128:ℝ)^alpha :=
    Real.rpow_le_rpow hrpos.le hr128 ha
  have h128pos : (0:ℝ) < (128:ℝ)^alpha := Real.rpow_pos_of_pos (by norm_num) _
  have hp : (r:ℝ)^(alpha+1) ≤ (128:ℝ)^alpha*(r:ℝ) := by
    rw [Real.rpow_add hrpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hpow hrpos.le
  calc
    _ ≤ (r:ℝ) := by
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ h128pos).mpr (by simpa only [mul_comm] using hp)
    _ ≤ _ := hcard

/-- Both positive, uniform small-radius constants for the actual graph. -/
theorem actual_small_sphere_bounds {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A : ℕ) (hb : 1 ≤ b) (hupper : ∀ j ∈ S.ratios, j ≤ A)
    (alpha U : ℝ) (ha : 0 ≤ alpha) (hU : 0 < U)
    (hscale : ∀ k, k ≤ S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha) :
    let cs := 1/(128:ℝ)^alpha
    let Cs := 128*((1+9*(b:ℝ)^(4*A+4))*U)
    0 < cs ∧ 0 < Cs ∧
      ∀ (c : Cell H S.length) (r : ℕ), 1 ≤ r → r < 128 → r ≤ (S.length-1)/2 →
        cs*(r:ℝ)^(alpha+1) ≤
          ((Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r}):ℝ) ∧
        ((Fintype.card {d : Cell H S.length // (cellGraph S.ratios encode).dist c d = r}):ℝ) ≤
          Cs*(r:ℝ)^(alpha+1) := by
  dsimp only
  refine ⟨by positivity, by positivity, ?_⟩
  intro c r hr hs hh
  exact ⟨actual_small_sphere_lower S encode alpha ha c r hr hs hh,
    actual_small_sphere_upper S encode A hb hupper alpha U ha hU hscale c r hr hs⟩

/-- The explicit scale comparison needed by the small-radius upper theorem
is derived from the actual balanced recipe and its scalar growth relation. -/
theorem balanced_fine_suffix_count_upper (lo hi b : ℕ) (theta alpha : ℝ) (m k : ℕ)
    (hlo : 0 < lo) (hhi : 0 < hi) (horder : lo ≤ hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (hk : k ≤ m)
    (ha : 0 ≤ alpha) (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ)) :
    (b:ℝ)^(m-k) ≤ (1/(((lo:ℝ)/hi)^alpha)) *
      (suffixScale (balancedRatios lo hi theta m) k : ℝ)^alpha := by
  have hc : 0 < ((lo:ℝ)/hi)^alpha :=
    Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hlo) (by exact_mod_cast hhi)) _
  have h := (balanced_suffix_power_bounds lo hi b theta alpha m k hlo hhi horder
    ht0 ht1 hk ha hgrowth).1
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hc).mpr
  nlinarith

/-- Small-radius sphere laws for the actual balanced carrier: no suffix-count,
ball-growth, sphere-count, optimizer or stabilization premise remains. -/
theorem balanced_actual_small_sphere_bounds {H : Type*} [Fintype H] {b : ℕ}
    (lo hi : ℕ) (theta alpha : ℝ) (m : ℕ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (horder : lo ≤ hi)
    (hoddlo : Odd lo) (hoddhi : Odd hi) (hb : 1 ≤ b)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (encode : H ≃ DigitWord b (balancedRatios lo hi theta m).length) :
    let cs := 1/(128:ℝ)^alpha
    let U := 1/(((lo:ℝ)/hi)^alpha)
    let Cs := 128*((1+9*(b:ℝ)^(4*(max lo hi)+4))*U)
    0 < cs ∧ 0 < Cs ∧
      ∀ (c : Cell H (balancedRatios lo hi theta m).prod) (r : ℕ),
        1 ≤ r → r < 128 → r ≤ ((balancedRatios lo hi theta m).prod-1)/2 →
        cs*(r:ℝ)^(alpha+1) ≤
          ((Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
            (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r}):ℝ) ∧
        ((Fintype.card {d : Cell H (balancedRatios lo hi theta m).prod //
            (cellGraph (balancedRatios lo hi theta m) encode).dist c d = r}):ℝ) ≤
          Cs*(r:ℝ)^(alpha+1) := by
  let S := balancedSubdivision lo hi theta m hlo hhi hoddlo hoddhi
  let U : ℝ := 1/(((lo:ℝ)/hi)^alpha)
  have hU : 0 < U := by
    apply one_div_pos.mpr
    exact Real.rpow_pos_of_pos (div_pos (by exact_mod_cast (show 0<lo by omega))
      (by exact_mod_cast (show 0<hi by omega))) _
  have hscale : ∀ k, k ≤ S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha := by
    intro k hk
    have hkm : k ≤ m := by simpa [S, balancedSubdivision, balancedRatios] using hk
    have hh := balanced_fine_suffix_count_upper lo hi b theta alpha m k
      (by omega) (by omega) horder ht0 ht1 hkm ha hgrowth
    simpa [S, balancedSubdivision, balancedRatios, U] using hh
  exact actual_small_sphere_bounds S encode (max lo hi) hb
    (balancedRatios_le_max lo hi theta m) alpha U ha hU hscale

end FractionalDimension.CarrierGeometry
#print axioms FractionalDimension.CarrierGeometry.actual_small_sphere_upper
#print axioms FractionalDimension.CarrierGeometry.actual_small_sphere_lower
#print axioms FractionalDimension.CarrierGeometry.actual_sphere_one_nonempty

#print axioms FractionalDimension.CarrierGeometry.balanced_actual_small_sphere_bounds
