import FractionalDimension.CarrierGateCounts

/-!
# Choosing actual suffix cutoffs

The cutoff is obtained from the finite product of the genuine subdivision
ratios. The bounds below are proved, rather than postulated scale regularity.
-/

namespace FractionalDimension.CarrierGeometry

/-- Below the side length, the first suffix at most r is within one actual
subdivision factor of r. -/
theorem exists_suffix_cutoff (S : SubdivisionData) (A r : ℕ)
    (hupper : ∀ j ∈ S.ratios, j ≤ A) (hr : 1 ≤ r) (hrL : r < S.length) :
    ∃ k : ℕ, 0 < k ∧ k ≤ S.ratios.length ∧
      suffixScale S.ratios k ≤ r ∧ r < A * suffixScale S.ratios k := by
  have hex : ∃ k : ℕ, k ≤ S.ratios.length ∧ suffixScale S.ratios k ≤ r := by
    refine ⟨S.ratios.length, le_rfl, ?_⟩
    simpa [suffixScale] using hr
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change k ≤ S.ratios.length ∧ suffixScale S.ratios k ≤ r at hk
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    have hprod : S.length ≤ r := by simpa [suffixScale, SubdivisionData.length] using hk.2
    omega
  have hprev : r < suffixScale S.ratios (k-1) := by
    have hmin := Nat.find_min hex (show k-1 < k by omega)
    have hprevbound : k-1 ≤ S.ratios.length := by omega
    omega
  let i : Fin S.ratios.length := ⟨k-1, by omega⟩
  have hfac := suffixScale_factor S.ratios i
  have hsucc : i.val + 1 = k := by dsimp [i]; omega
  rw [hsucc] at hfac
  have hi := hupper (S.ratios[i.val]) (List.getElem_mem i.isLt)
  have hmul := Nat.mul_le_mul_right (suffixScale S.ratios k) hi
  have hparent : suffixScale S.ratios (k-1) ≤ A * suffixScale S.ratios k := by
    simpa only [i, hfac] using hmul
  exact ⟨k,hkpos,hk.1,hk.2,hprev.trans_le hparent⟩

/-- Upper ball counting can use a true suffix at most the requested radius. -/
theorem exists_upper_ball_cutoff (S : SubdivisionData) (A R : ℕ)
    (hupper : ∀ j ∈ S.ratios, j ≤ A) (hR : 1 ≤ R) (hRL : R < S.length) :
    ∃ k : ℕ, k ≤ S.ratios.length ∧ suffixScale S.ratios k ≤ R ∧
      R ≤ A * suffixScale S.ratios k := by
  obtain ⟨k,hkpos,hkm,hqr,hRq⟩ := exists_suffix_cutoff S A R hupper hR hRL
  exact ⟨k,hkm,hqr,hRq.le⟩

/-- A radius R>=6 admits an actual fine suffix and coordinate rectangle with
sufficient routing budget, and the suffix is at least R/(6*A). -/
theorem exists_lower_ball_cutoff (S : SubdivisionData) (A R : ℕ)
    (hupper : ∀ j ∈ S.ratios, j ≤ A) (hR : 6 ≤ R) (hRL : R ≤ S.length) :
    ∃ k : ℕ, k ≤ S.ratios.length ∧
      3*suffixScale S.ratios k + 2*(R/4) ≤ R ∧
      R ≤ 6*A*suffixScale S.ratios k ∧ R/4+1 ≤ S.length := by
  have hr : 1 ≤ R/6 := by omega
  have hrL : R/6 < S.length := by omega
  obtain ⟨k,hkpos,hkm,hqr,hRq⟩ := exists_suffix_cutoff S A (R/6) hupper hr hrL
  have hbudget : 3*suffixScale S.ratios k + 2*(R/4) ≤ R := by omega
  have hscale : R ≤ 6*A*suffixScale S.ratios k := by
    have hmul : R ≤ 6*(A*suffixScale S.ratios k) := by omega
    simpa only [Nat.mul_assoc] using hmul
  exact ⟨k,hkm,hbudget,hscale,by omega⟩

/-- The resulting native lower count is available at every center. -/
theorem carrierBall_card_lower_actual_cutoff {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A R : ℕ) (hupper : ∀ j ∈ S.ratios, j ≤ A)
    (c : Cell H S.length) (hR : 6 ≤ R) (hRL : R ≤ S.length) :
    ∃ k : ℕ, k ≤ S.ratios.length ∧ R ≤ 6*A*suffixScale S.ratios k ∧
      b ^ (S.ratios.length-k) * (R/4+1)^2 ≤ (carrierBall encode c R).card := by
  obtain ⟨k,hkm,hbudget,hscale,hrL⟩ := exists_lower_ball_cutoff S A R hupper hR hRL
  have hc := carrierBall_card_lower S encode c k R (R/4) hbudget
  rw [min_eq_right hrL] at hc
  exact ⟨k,hkm,hscale,hc⟩

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.exists_suffix_cutoff
#print axioms FractionalDimension.CarrierGeometry.exists_upper_ball_cutoff
#print axioms FractionalDimension.CarrierGeometry.exists_lower_ball_cutoff
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_lower_actual_cutoff