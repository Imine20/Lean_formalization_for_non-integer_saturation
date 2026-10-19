import CarrierUnitMesh.UnitCoordinates
import FractionalDimension.CarrierFiniteModel

/-! SOURCE-ONLY candidate. Actual unit-graph counts come from the proved cell
ball theorems, exact quotient fibers and actual walks. The only numerical
inputs below concern digit counts versus suffix PRODUCTS; no desired sphere,
ball, diameter, connectivity or metric certificate is assumed. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Type*} {b : ℕ}

/-- The already proved cell lower coefficient, before its5L extension. -/
def cellGrowthLower (A : ℕ) (alpha l : ℝ) : ℝ :=
  min (1/(6:ℝ)^(alpha+2)) (l/(16*(6*(A:ℝ))^alpha))

def cellGrowthUpper (A b : ℕ) (U : ℝ) : ℝ :=
  (1+9*(b:ℝ)^(4*A+4))*U

/-- The12 factor handles the integer cutoff and every microscopic radius. -/
def fineGrowthLower (A : ℕ) (alpha l : ℝ) : ℝ :=
  min 1 (cellGrowthLower A alpha l/(5:ℝ)^(alpha+2))/(12:ℝ)^(alpha+2)

def fineGrowthUpper (A b : ℕ) (U : ℝ) : ℝ :=
  9*max 1 (cellGrowthUpper A b U)

def coarseGrowthLower (A b : ℕ) (alpha l : ℝ) : ℝ :=
  fineGrowthLower A alpha l/(4*(b:ℝ)^2)

def coarseGrowthUpper (A b : ℕ) (alpha U : ℝ) : ℝ :=
  (2:ℝ)^(alpha+2)*fineGrowthUpper A b U

theorem unit_growth_constants_pos (A b : ℕ) (alpha l U : ℝ)
    (hA : 1≤A) (hb : 1≤b) (hl : 0<l) :
    0<fineGrowthLower A alpha l ∧ 0<fineGrowthUpper A b U ∧
      0<coarseGrowthLower A b alpha l ∧ 0<coarseGrowthUpper A b alpha U := by
  have hAr : (0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
  have hbr : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hc : 0<cellGrowthLower A alpha l := by
    unfold cellGrowthLower
    apply lt_min <;> positivity
  have hf : 0<fineGrowthLower A alpha l := by
    unfold fineGrowthLower
    apply div_pos
    · exact lt_min (by norm_num) (div_pos hc (by positivity))
    · positivity
  have hF : 0<fineGrowthUpper A b U := by
    unfold fineGrowthUpper
    have hm : (1:ℝ)≤max 1 (cellGrowthUpper A b U) := le_max_left _ _
    positivity
  exact ⟨hf,hF,div_pos hf (by positivity),by unfold coarseGrowthUpper; positivity⟩

/-- This identifies two definitions on the SAME cell graph, not distinct metrics. -/
theorem cellBall_eq_carrierBall [Fintype H] (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length) (r : ℕ) :
    cellBall S e c r=carrierBall e c r := by
  classical
  ext d
  exact (mem_cellBall S e c d r).trans (CarrierGeometry.mem_carrierBall (js := S.ratios) e c d r).symm

/-- All natural radii, with max(1,r) at the unavoidable singleton scale. -/
theorem fineBall_power_upper (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (A : ℕ) (hb : 1≤b)
    (hupper : ∀ j∈S.ratios, j≤A) (alpha U : ℝ) (ha : 0≤alpha) (hU : 0<U)
    (hscale : ∀ k, k≤S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha)
    (v : RefinedVertex S.ratios e) (r : ℕ) :
    ((refinedBall S e v r).card:ℝ) ≤ fineGrowthUpper A b U*((max 1 r:ℕ):ℝ)^(alpha+2) := by
  letI : Fintype H := encodedSheetFintype e
  by_cases hr : r=0
  · subst r
    have hg : ((refinedBall S e v 0).card:ℝ) ≤ 9 := by
      exact_mod_cast (by simpa only [cellBall_zero,Finset.card_singleton,Nat.mul_one] using
        refinedBall_card_le_nine_cellBall S e v 0)
    have hC : (9:ℝ)≤fineGrowthUpper A b U := by
      unfold fineGrowthUpper
      nlinarith [le_max_left (1:ℝ) (cellGrowthUpper A b U)]
    simpa only [max_eq_left (Nat.zero_le 1),Nat.cast_one,Real.one_rpow,mul_one] using hg.trans hC
  · have hr1 : 1≤r := by omega
    have hg : ((refinedBall S e v r).card:ℝ) ≤ 9*((cellBall S e (incidentCell S e v) r).card:ℝ) := by
      exact_mod_cast refinedBall_card_le_nine_cellBall S e v r
    have hc : ((cellBall S e (incidentCell S e v) r).card:ℝ) ≤
        cellGrowthUpper A b U*(r:ℝ)^(alpha+2) := by
      rw [cellBall_eq_carrierBall]
      exact carrierBall_power_upper S e A hb hupper alpha U ha hU hscale _ r hr1
    rw [Nat.max_eq_right hr1]
    calc
      _ ≤ 9*((cellBall S e (incidentCell S e v) r).card:ℝ) := hg
      _ ≤ 9*(cellGrowthUpper A b U*(r:ℝ)^(alpha+2)) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = (9*cellGrowthUpper A b U)*(r:ℝ)^(alpha+2) := by ring
      _ ≤ fineGrowthUpper A b U*(r:ℝ)^(alpha+2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold fineGrowthUpper
        nlinarith [le_max_right (1:ℝ) (cellGrowthUpper A b U)]

/-- Lower growth through an explicit bound that contains the ACTUAL diameter. -/
theorem fineBall_power_lower (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (A : ℕ) (hA : 1≤A)
    (hupper : ∀ j∈S.ratios, j≤A) (alpha l : ℝ) (ha : 0≤alpha) (hl : 0<l)
    (hscale : ∀ k, k≤S.ratios.length →
      l*(suffixScale S.ratios k:ℝ)^alpha ≤ (b:ℝ)^(S.ratios.length-k))
    (v : RefinedVertex S.ratios e) (r : ℕ) (hrD : r≤20*S.length+4) :
    fineGrowthLower A alpha l*((max 1 r:ℕ):ℝ)^(alpha+2) ≤ ((refinedBall S e v r).card:ℝ) := by
  letI : Fintype H := encodedSheetFintype e
  let beta := alpha+2
  let cJ := cellGrowthLower A alpha l/(5:ℝ)^beta
  have hbeta : 0≤beta := by dsimp [beta]; linarith
  have hApos : (0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
  have hc0 : 0<cellGrowthLower A alpha l := by
    unfold cellGrowthLower
    apply lt_min <;> positivity
  have hcJ : 0<cJ := div_pos hc0 (by positivity)
  have h12 : 0<(12:ℝ)^beta := by positivity
  change (min 1 cJ/(12:ℝ)^beta)*((max 1 r:ℕ):ℝ)^beta ≤ _
  by_cases hr : r<6
  · have hr12 : ((max 1 r:ℕ):ℝ)≤12 := by exact_mod_cast (show max 1 r≤12 by omega)
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg (max 1 r)) hr12 hbeta
    have hcard : (1:ℝ)≤((refinedBall S e v r).card:ℝ) := by
      exact_mod_cast refinedBall_card_pos S e v r
    calc
      _ ≤ (1/(12:ℝ)^beta)*((max 1 r:ℕ):ℝ)^beta :=
        mul_le_mul_of_nonneg_right
          ((div_le_div_iff_of_pos_right h12).mpr (min_le_left _ _)) (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div]; exact (div_le_one h12).mpr hp
      _ ≤ _ := hcard
  · have hr6 : 6≤r := by omega
    let t := (r-2)/4
    have ht1 : 1≤t := by dsimp [t]; omega
    have htL : t≤5*S.length := by dsimp [t]; omega
    have hrt : r≤12*t := by dsimp [t]; omega
    have hrtR : (r:ℝ)≤12*(t:ℝ) := by exact_mod_cast hrt
    have hp : (r:ℝ)^beta ≤ (12:ℝ)^beta*(t:ℝ)^beta := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg r) hrtR hbeta
      rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg t)] at h
    have hc : cJ*(t:ℝ)^beta ≤ ((cellBall S e (incidentCell S e v) t).card:ℝ) := by
      rw [cellBall_eq_carrierBall]
      exact carrierBall_lower_through_diameter S e beta (cellGrowthLower A alpha l) hbeta hc0
        (fun c n hn hnL => carrierBall_power_lower S e A hA hupper alpha l ha hl hscale c n hn hnL)
        _ t ht1 htL
    have hg : ((cellBall S e (incidentCell S e v) t).card:ℝ) ≤ ((refinedBall S e v r).card:ℝ) := by
      exact_mod_cast (show (cellBall S e (incidentCell S e v) t).card≤(refinedBall S e v r).card from
        cellBall_card_le_refinedBall S e v r)
    rw [Nat.max_eq_right (show 1≤r by omega)]
    calc
      _ ≤ (min 1 cJ/(12:ℝ)^beta)*((12:ℝ)^beta*(t:ℝ)^beta) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = min 1 cJ*(t:ℝ)^beta := by field_simp [ne_of_gt h12]
      _ ≤ cJ*(t:ℝ)^beta := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := hc.trans hg

theorem coarseBall_power_upper (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (A : ℕ) (hb : 1≤b)
    (hupper : ∀ j∈S.ratios, j≤A) (alpha U : ℝ) (ha : 0≤alpha) (hU : 0<U)
    (hscale : ∀ k, k≤S.ratios.length →
      (b:ℝ)^(S.ratios.length-k) ≤ U*(suffixScale S.ratios k:ℝ)^alpha)
    (u : CarrierVertex S.ratios e) (r : ℕ) :
    ((coarseBall S e u r).card:ℝ) ≤ coarseGrowthUpper A b alpha U*((max 1 r:ℕ):ℝ)^(alpha+2) := by
  have hg : ((coarseBall S e u r).card:ℝ) ≤ ((refinedBall S e (doubleVertex e u) (2*r)).card:ℝ) := by
    exact_mod_cast coarseBall_card_le_refinedBall_twice S e u r
  have hf := fineBall_power_upper S e A hb hupper alpha U ha hU hscale (doubleVertex e u) (2*r)
  have hrad : ((max 1 (2*r):ℕ):ℝ)≤2*((max 1 r:ℕ):ℝ) := by
    exact_mod_cast (show max 1 (2*r)≤2*max 1 r by omega)
  have hp : ((max 1 (2*r):ℕ):ℝ)^(alpha+2) ≤ (2:ℝ)^(alpha+2)*((max 1 r:ℕ):ℝ)^(alpha+2) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg (max 1 (2*r))) hrad (by linarith : 0≤alpha+2)
    rwa [Real.mul_rpow (by norm_num) (by positivity)] at h
  have hC : 0≤fineGrowthUpper A b U := by
    unfold fineGrowthUpper
    have hm := le_max_left (1:ℝ) (cellGrowthUpper A b U)
    positivity
  calc
    _ ≤ fineGrowthUpper A b U*((max 1 (2*r):ℕ):ℝ)^(alpha+2) := hg.trans hf
    _ ≤ fineGrowthUpper A b U*((2:ℝ)^(alpha+2)*((max 1 r:ℕ):ℝ)^(alpha+2)) :=
      mul_le_mul_of_nonneg_left hp hC
    _ = _ := by unfold coarseGrowthUpper; ring

theorem coarseBall_power_lower (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (A : ℕ) (hb : 1≤b) (hA : 1≤A)
    (hupper : ∀ j∈S.ratios, j≤A) (alpha l : ℝ) (ha : 0≤alpha) (hl : 0<l)
    (hscale : ∀ k, k≤S.ratios.length →
      l*(suffixScale S.ratios k:ℝ)^alpha ≤ (b:ℝ)^(S.ratios.length-k))
    (u : CarrierVertex S.ratios e) (r : ℕ) (hrD : r≤20*S.length+4) :
    coarseGrowthLower A b alpha l*((max 1 r:ℕ):ℝ)^(alpha+2) ≤ ((coarseBall S e u r).card:ℝ) := by
  have hf := fineBall_power_lower S e A hA hupper alpha l ha hl hscale (doubleVertex e u) r hrD
  have hg : ((refinedBall S e (doubleVertex e u) r).card:ℝ) ≤
      (4*(b:ℝ)^2)*((coarseBall S e u r).card:ℝ) := by
    exact_mod_cast (by simpa only [floor_doubleVertex] using
      refinedBall_card_le_coarseBall hb S e (doubleVertex e u) r)
  have hbpos : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hd : (0:ℝ)<4*(b:ℝ)^2 := by positivity
  unfold coarseGrowthLower
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hd).mpr (by nlinarith [hf.trans hg])

end
end FractionalDimension.CarrierUnitMesh
