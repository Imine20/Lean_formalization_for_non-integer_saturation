import FractionalDimension.CarrierBallBounds
import FractionalDimension.GateWindow

/-!
# Counting the coarse gate orders visible to an actual ball

A coarse licensed gate lies on the cutoff suffix grid. Distinct orders cannot
license the same coordinate. The quotient-window injection therefore bounds
coarse variation uniformly, independently of the depth and the center.
-/

namespace FractionalDimension.CarrierGeometry

noncomputable def coarseAxisOrders (js : List ℕ) (k x R : ℕ) : Finset (Fin js.length) := by
  classical
  exact Finset.univ.filter (fun i => i.val < k ∧
    ∃ t : ℕ, x ≤ t + R ∧ t ≤ x + R + 1 ∧ GateAt js i t)

/-- At most 2*A+2 coarse digit orders appear on either coordinate axis. -/
theorem coarseAxisOrders_card_le (S : SubdivisionData) (k x R A : ℕ)
    (hR : R ≤ A * suffixScale S.ratios k) :
    (coarseAxisOrders S.ratios k x R).card ≤ 2*A+2 := by
  classical
  let q := suffixScale S.ratios k
  have hq : 0 < q := S.suffixScale_pos k
  let C := coarseAxisOrders S.ratios k x R
  have hwitness (i : C) : ∃ t : ℕ, x ≤ t + R ∧ t ≤ x + R + 1 ∧ GateAt S.ratios i.val t :=
    (Finset.mem_filter.mp i.property).2.2
  let t (i : C) := Classical.choose (hwitness i)
  have ht (i : C) : x ≤ t i + R ∧ t i ≤ x + R + 1 ∧ GateAt S.ratios i.val (t i) :=
    Classical.choose_spec (hwitness i)
  let W := Finset.Icc (x/q-A) (x/q+A+1)
  let f : C → W := fun i => ⟨t i / q,
    CarrierGateArithmetic.quotient_mem_window q R A x (t i) hq hR (ht i).1 (ht i).2.1⟩
  have hinj : Function.Injective f := by
    intro i j heq
    have hquot : t i / q = t j / q := congrArg Subtype.val heq
    have hi : i.val.val < k := (Finset.mem_filter.mp i.property).2.1
    have hj : j.val.val < k := (Finset.mem_filter.mp j.property).2.1
    have hdi : q ∣ t i := coarse_gate_dvd_cutoff_grid hi (ht i).2.2
    have hdj : q ∣ t j := coarse_gate_dvd_cutoff_grid hj (ht j).2.2
    have hcoord : t i = t j := by
      calc
        t i = (t i / q) * q := (Nat.div_mul_cancel hdi).symm
        _ = (t j / q) * q := congrArg (fun a => a*q) hquot
        _ = t j := Nat.div_mul_cancel hdj
    apply Subtype.ext
    exact gate_order_unique (ht i).2.2 (hcoord.symm ▸ (ht j).2.2)
  have hc := Fintype.card_le_of_injective f hinj
  have hc' : C.card ≤ W.card := by simpa only [Fintype.card_coe] using hc
  exact hc'.trans (CarrierGateArithmetic.quotient_window_card A x q)

/-- Every visible digit order is either fine or visible on one coarse axis. -/
theorem nearGateOrders_subset (js : List ℕ) (k x y R : ℕ) :
    nearGateOrders js x y R ⊆ fineIndices js k ∪
      coarseAxisOrders js k x R ∪ coarseAxisOrders js k y R := by
  classical
  intro i hi
  by_cases hik : k ≤ i.val
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_fineIndices js k i).mpr hik))
  · have hik' : i.val < k := by omega
    rcases (Finset.mem_filter.mp hi).2 with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik',hx⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik',hy⟩)

/-- The only depth-dependent sheet variation is the actual fine suffix length. -/
theorem nearGateOrders_card_le (S : SubdivisionData) (k x y R A : ℕ)
    (hR : R ≤ A * suffixScale S.ratios k) :
    (nearGateOrders S.ratios x y R).card ≤ S.ratios.length - k + 4*A+4 := by
  have hs := Finset.card_le_card (nearGateOrders_subset S.ratios k x y R)
  have hu := Finset.card_union_le
    (fineIndices S.ratios k ∪ coarseAxisOrders S.ratios k x R)
    (coarseAxisOrders S.ratios k y R)
  have hu' := Finset.card_union_le
    (fineIndices S.ratios k) (coarseAxisOrders S.ratios k x R)
  have hx := coarseAxisOrders_card_le S k x R A hR
  have hy := coarseAxisOrders_card_le S k y R A hR
  rw [fineIndices_card] at hu'
  omega

/-- Uniform coarse gate count applied to the actual native ball cardinality. -/
theorem carrierBall_card_upper_cutoff {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (hb : 1 ≤ b) (c : Cell H S.length) (R k A : ℕ)
    (hR : R ≤ A * suffixScale S.ratios k) :
    (carrierBall encode c R).card ≤
      b ^ (S.ratios.length-k) * b ^ (4*A+4) * (2*R+1)^2 := by
  have hc := carrierBall_card_upper S encode c R
  have hn := nearGateOrders_card_le S k c.x.val c.y.val R A hR
  have hp := pow_le_pow_right' hb hn
  calc
    _ ≤ _ := hc
    _ ≤ b^(S.ratios.length-k+4*A+4)*(2*R+1)^2 := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [show S.ratios.length-k+4*A+4 = (S.ratios.length-k)+(4*A+4) by omega, pow_add]

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.coarseAxisOrders_card_le
#print axioms FractionalDimension.CarrierGeometry.nearGateOrders_subset
#print axioms FractionalDimension.CarrierGeometry.nearGateOrders_card_le
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_upper_cutoff