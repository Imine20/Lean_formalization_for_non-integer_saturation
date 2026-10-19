import FractionalDimension.CarrierDigitRouting
import FractionalDimension.CarrierRoutingBudget

namespace FractionalDimension.CarrierGeometry

/-- The manuscript's undoubled stage coordinate t_h=sum_(a=1)^h q_a. -/
noncomputable def stageCoordinate (js : List ℕ) (h : ℕ) : ℕ :=
  ∑ a ∈ Finset.range h, suffixScale js (a+1)

@[simp] theorem stageCoordinate_zero (js : List ℕ) : stageCoordinate js 0=0 := by
  simp [stageCoordinate]

theorem stageCoordinate_succ (js : List ℕ) (h : ℕ) :
    stageCoordinate js (h+1)=stageCoordinate js h+suffixScale js (h+1) :=
  Finset.sum_range_succ _ _

/-- Every preceding stage summand is divisible by the next parent spacing. -/
theorem suffixScale_dvd_stageCoordinate (js : List ℕ) (h : ℕ) :
    suffixScale js h ∣ stageCoordinate js h := by
  apply Finset.dvd_sum
  intro a ha
  have ha' : a<h := Finset.mem_range.mp ha
  exact suffixScale_dvd (by omega : a+1≤h)

theorem stageCoordinate_le_budget (js : List ℕ) (h : ℕ) (hh : h≤js.length) :
    stageCoordinate js h≤CarrierGateArithmetic.suffixBudget js := by
  rw [CarrierGateArithmetic.suffixBudget_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hh)
  intro _ _ _
  exact Nat.zero_le _

/-- Every actual stage lies strictly inside the carrier square. -/
theorem stageCoordinate_lt_length (S : SubdivisionData) (h : ℕ) (hh : h≤S.ratios.length) :
    stageCoordinate S.ratios h<S.length := by
  have h1 := stageCoordinate_le_budget S.ratios h hh
  have h2 := CarrierGateArithmetic.suffixBudget_bound S.ratios S.three_le
  change _<S.ratios.prod
  omega

theorem stageCoordinate_succ_pos (S : SubdivisionData) (h : ℕ) :
    0<stageCoordinate S.ratios (h+1) := by
  rw [stageCoordinate_succ]
  have := S.suffixScale_pos (h+1)
  omega

theorem stageCoordinate_succ_strict (S : SubdivisionData) (h : ℕ) :
    stageCoordinate S.ratios h<stageCoordinate S.ratios (h+1) := by
  rw [stageCoordinate_succ]
  exact Nat.lt_add_of_pos_right (S.suffixScale_pos (h+1))

/-- A stage licenses exactly its designated digit order, using the actual
parent product and the actual positive integer child spacing. -/
theorem stageCoordinate_gate (S : SubdivisionData) (i : Fin S.ratios.length) :
    GateAt S.ratios i (stageCoordinate S.ratios (i.val+1)) := by
  have hprior := suffixScale_dvd_stageCoordinate S.ratios i.val
  have hchild : suffixScale S.ratios (i.val+1) ∣ stageCoordinate S.ratios i.val :=
    (suffixScale_dvd (Nat.le_succ i.val)).trans hprior
  have hpos := S.suffixScale_pos (i.val+1)
  have hj : 3≤S.ratios[i.val] := S.three_le _ (List.getElem_mem i.isLt)
  have hlt : suffixScale S.ratios (i.val+1)<suffixScale S.ratios i.val := by
    rw [suffixScale_factor S.ratios i]
    have hm := Nat.mul_le_mul_right (suffixScale S.ratios (i.val+1)) hj
    omega
  change _∣_ ∧ ¬_∣_
  rw [stageCoordinate_succ]
  constructor
  · exact Nat.dvd_add hchild (dvd_refl _)
  · intro hd
    have hlast : suffixScale S.ratios i.val ∣ suffixScale S.ratios (i.val+1) :=
      (Nat.dvd_add_right hprior).mp hd
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hlast

end FractionalDimension.CarrierGeometry