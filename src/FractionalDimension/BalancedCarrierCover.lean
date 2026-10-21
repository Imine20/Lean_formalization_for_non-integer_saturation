import FractionalDimension.CarrierFiniteModel
import FractionalDimension.BalancedSuffixPowers

set_option backward.isDefEq.respectTransparency false

/-!
# The uniform cover theorem for the actual balanced fractional carrier

Actual floor-increment ratios, licensed-wall quotient paths, original sheet
labels, all-center ball counting, and finite disjoint-ball packing are assembled
here. There is no assumed covering, ball-growth, or separator input.
-/

namespace FractionalDimension.CarrierGeometry

/-- The actual balanced carrier has uniform covering exponent alpha+2.
All scale comparison and all-center ball estimates are proved internally.
The sheet types remain the original H_m supplied by the prefix encoding. -/
theorem balanced_carrier_uniformCover {H : ℕ → Type*}
    [∀ m, Fintype (H m)] [∀ m, Nonempty (H m)]
    {lo hi b : ℕ} {theta alpha : ℝ}
    (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha) (hb : 1 ≤ b)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (encode : ∀ m, H m ≃ DigitWord b (balancedRatios lo hi theta m).length) :
    let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
    UniformCover (fun m => carrierFiniteSize (H m) (S m))
      (fun m => carrierFiniteGraph (S m) (encode m)) (alpha+2) := by
  let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
  change UniformCover (fun m => carrierFiniteSize (H m) (S m))
    (fun m => carrierFiniteGraph (S m) (encode m)) (alpha+2)
  have hloPos : 0 < lo := by omega
  have hhiPos : 0 < hi := by omega
  obtain ⟨l,U,hl,hU,hcompare⟩ := balanced_fine_count_comparison hloPos hhiPos
    horder ht0 ht1 ha b hgrowth
  have hlen (m : ℕ) : (S m).ratios.length = m := by
    simp only [S, balancedSubdivision, balancedRatios, List.length_ofFn]
  have hupper (m j : ℕ) (hj : j ∈ (S m).ratios) : j ≤ hi := by
    change j ∈ List.ofFn (fun i : Fin m => BalancedScales.factor lo hi theta i.val) at hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    unfold BalancedScales.factor
    split_ifs
    · exact le_rfl
    · exact horder
  have hscaleLower (m k : ℕ) (hk : k ≤ (S m).ratios.length) :
      l*(suffixScale (S m).ratios k:ℝ)^alpha ≤ (b:ℝ)^((S m).ratios.length-k) := by
    have hkm : k ≤ m := by simpa only [hlen] using hk
    rw [hlen]
    simpa only [S, balancedSubdivision] using (hcompare m k hkm).1
  have hscaleUpper (m k : ℕ) (hk : k ≤ (S m).ratios.length) :
      (b:ℝ)^((S m).ratios.length-k) ≤ U*(suffixScale (S m).ratios k:ℝ)^alpha := by
    have hkm : k ≤ m := by simpa only [hlen] using hk
    rw [hlen]
    simpa only [S, balancedSubdivision] using (hcompare m k hkm).2
  let c0 := min (1/(6:ℝ)^(alpha+2)) (l/(16*(6*(hi:ℝ))^alpha))
  have hc0 : 0 < c0 := by
    apply lt_min
    · positivity
    · positivity
  have h5 : 0 < (5:ℝ)^(alpha+2) := by positivity
  let C := (1+9*(b:ℝ)^(4*hi+4))*U
  have hC : 0 < C := by dsimp [C]; positivity
  refine AhlforsCovering.uniformCover_of_nat_ball_counts (by linarith)
    (div_pos hc0 h5) hC (fun m => carrierFiniteGraph_connected (S m) (encode m))
    (fun m => 5*(S m).length)
    (fun m v w => carrierFiniteGraph_distance_le (S m) (encode m) v w) ?_ ?_
  · intro m v R hR hRD
    rw [carrierFiniteGraph_ball_card]
    apply carrierBall_lower_through_diameter (S m) (encode m) (alpha+2) c0 (by linarith) hc0
    · intro w t ht htL
      exact carrierBall_power_lower (S m) (encode m) hi (by omega) (hupper m)
        alpha l ha hl (hscaleLower m) w t ht htL
    · exact hR
    · exact hRD
  · intro m v R hR
    rw [carrierFiniteGraph_ball_card]
    exact carrierBall_power_upper (S m) (encode m) hi hb (hupper m)
      alpha U ha hU (hscaleUpper m) _ R hR

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.balanced_carrier_uniformCover