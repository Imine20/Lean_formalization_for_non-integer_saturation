import FractionalDimension.ParameterNumerics
import FractionalDimension.ParameterAuxiliary
import FractionalDimension.ParameterPadding
import FractionalDimension.WideAvailableDegrees

set_option maxHeartbeats 3000000
namespace FractionalDimension.ParameterAmplification
open scoped BigOperators
open GKDistance CongruenceExpanders WideWordOccurrences ParameterAuxiliary
noncomputable section
universe u

/-- Concrete finite data with no numerical or auxiliary existence premise. -/
theorem fixed_data (I : Type*) [Fintype I] [Nonempty I]
    (h : ℕ) (hI : Fintype.card I = 2^h) (epsilon nu : ℝ)
    (he : 0 < epsilon) (hn : 0 ≤ nu) (hn1 : nu < 1) :
    ∃ s q v : ℕ, 4 ≤ s ∧ 0 < q ∧ 0 < v ∧
      ∃ e : BitGroup (h*q) ≃ Labels I q,
      ∃ t : Fin (2^v) → Fin s → BitGroup (h*q),
      ∃ l : ℝ, (∀ j, (t j)⁻¹ = t j) ∧
        SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l ∧
        l ≤ 1 ∧ nu^q ≤ l^2 ∧
        (1+(s:ℝ)+(s:ℝ)^2)*l^(s-3)*(((2^v:ℕ):ℝ)^s)^(1/2-epsilon) < 1 := by
  obtain ⟨s,c,v,hs,hc,hv,hlpos,hl,hparam,hstrict⟩ :=
    ParameterNumerics.exists_parameters epsilon nu he hn hn1 h
  let q := c*v
  have hcard : Fintype.card (BitGroup (h*q)) = Fintype.card (Labels I q) := by
    rw [card_bitGroup, labels_card, hI, ← pow_mul]
  let e := Fintype.equivOfCardEq hcard
  obtain ⟨t,hinv,haux⟩ := exists_dyadic_cloud s (h*q) v
  refine ⟨s,q,v,hs,Nat.mul_pos hc hv,hv,e,t,_,hinv,?_,hl,hparam,hstrict⟩
  simpa only [q, Nat.cast_mul, mul_assoc] using haux

/-- All choices, including the block count, precede the finite group and its
original generators. The only analytic input is their genuine uniform gap. -/
theorem dyadic_uniform (I : Type*) [Fintype I] [Nonempty I]
    (h : ℕ) (hI : Fintype.card I = 2^h) (epsilon nu : ℝ)
    (he : 0 < epsilon) (hn : 0 ≤ nu) (hn1 : nu < 1) :
    ∃ s q v : ℕ, ∃ hs : 4 ≤ s,
      letI : NeZero s := ⟨by omega⟩
      0 < q ∧ 0 < v ∧
      ∃ e : BitGroup (h*q) ≃ Labels I q,
      ∃ t : Fin (2^v) → Fin s → BitGroup (h*q),
      (∀ j, (t j)⁻¹ = t j) ∧
      ∀ L : ℝ, ∃ k : ℕ,
        let N := s*k
        let Delta : ℕ := 2 * ((2^(h*q))^(s+1) * (2^v)^N)
        L ≤ (Delta:ℝ) ∧
        ∀ (G : Type u) [Group G] [Fintype G] (a : I → G),
          SpectralBound (normalizedAdj a) nu →
          SpectralBound (normalizedAdj (symmetrize
            (wordLabels WideCompleteOuter.rotation t
              (fun d => powerLabels a q (e d)) 0 N)))
            (2*(Delta:ℝ)^(-1/2+epsilon)) := by
  obtain ⟨s,q,v,hs,hq,hv,e,t,l,hinv,haux,hl,hparam,hstrict⟩ :=
    fixed_data I h hI epsilon nu he hn hn1
  have hs0 : s ≠ 0 := by omega
  letI : NeZero s := ⟨hs0⟩
  refine ⟨s,q,v,hs,hq,hv,e,t,hinv,?_⟩
  intro L
  let A : ℝ := 2*((2:ℝ)^(h*q))^(s+1)
  let d : ℝ := (((2^v:ℕ):ℝ)^s)
  let B : ℝ := (1+(s:ℝ)+(s:ℝ)^2)*l^(s-3)
  have hdv : (1:ℝ) < (2^v:ℕ) := by
    exact_mod_cast one_lt_pow₀ (by norm_num : (1:ℕ)<2) (by omega : v ≠ 0)
  have hl0 := haux.1
  have hd : 1 < d := one_lt_pow₀ hdv hs0
  obtain ⟨k,hlarge,hdec⟩ := WideDegreeDecay.exists_large_degree
    A d B (1/2-epsilon) L (by dsimp [A]; positivity) hd
      (by dsimp [B]; positivity) hstrict
  refine ⟨k,?_,?_⟩
  · convert hlarge using 1
    simp only [A,d,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← pow_mul]
    ring_nf
  · intro G _ _ a hgap
    have hh := prepowered_inverse_spectral a nu hgap q e t l haux hl hparam
      (by omega : 3 ≤ s) (s*k)
    have hk : s*k/s = k := by rw [Nat.mul_comm, Nat.mul_div_left k (by omega)]
    rw [hk] at hh
    have hbound := spectral_mono hh hdec
    convert hbound using 1
    simp only [A,d,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← pow_mul]
    congr 2 <;> ring

/-- Arbitrary positive original occurrence degree, padded by actual identities.
The target rate has no numerical selection or auxiliary existence hypotheses. -/
theorem uniform (I : Type*) [Fintype I] [Nonempty I]
    (epsilon nu : ℝ) (he : 0 < epsilon) (hn : 0 ≤ nu) (hn1 : nu < 1) :
    ∃ h pad : ℕ, Fintype.card I+pad = 2^h ∧
    ∃ s q v : ℕ, ∃ hs : 4 ≤ s,
      letI : NeZero s := ⟨by omega⟩
      0 < q ∧ 0 < v ∧
      ∃ e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q,
      ∃ t : Fin (2^v) → Fin s → BitGroup (h*q),
      (∀ j, (t j)⁻¹ = t j) ∧
      ∀ L : ℝ, ∃ k : ℕ,
        let N := s*k
        let Delta : ℕ := 2 * ((2^(h*q))^(s+1) * (2^v)^N)
        L ≤ (Delta:ℝ) ∧
        ∀ (G : Type u) [Group G] [Fintype G] (a : I → G),
          SpectralBound (normalizedAdj a) nu →
          SpectralBound (normalizedAdj (symmetrize
            (wordLabels WideCompleteOuter.rotation t
              (fun d => powerLabels (ParameterPadding.labels a pad) q (e d)) 0 N)))
            (2*(Delta:ℝ)^(-1/2+epsilon)) := by
  obtain ⟨h,pad,hcard⟩ := ParameterPadding.exists_dyadic_padding (I := I)
  let mu : ℝ := ((Fintype.card I:ℝ)/(Fintype.card I+pad))*nu +
      (pad:ℝ)/(Fintype.card I+pad)
  have hm0 : 0 ≤ mu := by dsimp [mu]; positivity
  have hm1 : mu < 1 := ParameterPadding.gap_lt_one nu hn1 pad
  have hU : Fintype.card (I ⊕ Fin pad) = 2^h := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hcard
  obtain ⟨s,q,v,hs,hq,hv,e,t,hinv,hall⟩ :=
    dyadic_uniform (I ⊕ Fin pad) h hU epsilon mu he hm0 hm1
  refine ⟨h,pad,hcard,s,q,v,hs,hq,hv,e,t,hinv,?_⟩
  intro L
  obtain ⟨k,hlarge,hbound⟩ := hall L
  refine ⟨k,hlarge,?_⟩
  intro G _ _ a hgap
  exact hbound G (ParameterPadding.labels a pad) (ParameterPadding.spectral a nu hgap pad)

end
end FractionalDimension.ParameterAmplification
