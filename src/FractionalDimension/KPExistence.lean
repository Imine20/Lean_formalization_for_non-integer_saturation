import FractionalDimension.KPPropertyStar

namespace FractionalDimension.KPExistence
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection KPSparse KPPropertyStar KPHamming
variable {K : Type*} [Fintype K]

/-- Actual existence of a prescribed-dimensional code satisfying sparse Property
(*) simultaneously with its dual, under explicit numerical Hamming-ball bounds. -/
theorem exists_code_dual_propertyStar (u r t s : ℕ) (hs : 2 ≤ s)
    (hu : u ≤ Fintype.card K) (hc : 16*s ≤ Fintype.card K-u)
    (hd : 16*s ≤ u) (hr : r ≤ 16*s)
    (hb : (hammingBall (K := K) t).card ≤ 2^s) :
    ∃ C : Submodule F2 (K → F2), Module.finrank F2 C = u ∧
      PropertyStar C r t ∧ PropertyStar (binaryDual C) r t := by
  classical
  let S := subspacesWithin (⊤ : Submodule F2 (K → F2)) u
  let A := propertyStarBad (K := K) u r t
  let B := (propertyStarBad (K := K) (Fintype.card K-u) r t).image binaryDual
  have hp : (0 : ℚ) < S.card := by exact_mod_cast ensemble_card_pos u hu
  have hA : (A.card : ℚ) ≤ S.card/3 := by
    have h := propertyStarBad_fraction_le_third (K := K) u r t s hs hu hc hr hb
    simpa [div_eq_mul_inv, mul_comm] using (div_le_iff₀ hp).mp h
  have he := complementary_ensemble_card (K := K) u hu
  have hB : (B.card : ℚ) ≤ S.card/3 := by
    have h := propertyStarBad_fraction_le_third (K := K) (Fintype.card K-u) r t s hs
      (by omega) (by omega) hr hb
    rw [← he] at h
    have hi : B.card ≤ (propertyStarBad (K := K) (Fintype.card K-u) r t).card := Finset.card_image_le
    have hi' : (B.card : ℚ) ≤ (propertyStarBad (K := K) (Fintype.card K-u) r t).card := by exact_mod_cast hi
    apply hi'.trans
    simpa [div_eq_mul_inv, mul_comm] using (div_le_iff₀ hp).mp h
  have hsum : A.card+B.card < S.card := by
    have hh : (A.card : ℚ)+(B.card : ℚ) < S.card := by linarith
    exact_mod_cast hh
  obtain ⟨C, hC, hnA, hnB⟩ := exists_outside_two S A B hsum
  have hdim : Module.finrank F2 C = u := by simpa [S, subspacesWithin] using hC
  refine ⟨C, hdim, ?_, ?_⟩
  · by_contra hn
    exact hnA ((mem_propertyStarBad C u r t).mpr ⟨hdim, hn⟩)
  · by_contra hn
    have hdim' : Module.finrank F2 (binaryDual C) = Fintype.card K-u := by rw [binaryDual_finrank, hdim]
    have hmem := (mem_propertyStarBad (binaryDual C) (Fintype.card K-u) r t).mpr ⟨hdim', hn⟩
    exact hnB (Finset.mem_image.mpr ⟨binaryDual C, hmem, binaryDual_involutive C⟩)

/-- Concrete binary quarter-rate existence, with a positive relative sparsity
threshold, on the unbounded sequence n=1024*d. This asserts Property (*),
not ProductExpansion. -/
theorem exists_quarter_code_dual_propertyStar (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : Submodule F2 (Fin (1024*d) → F2), Module.finrank F2 C = 256*d ∧
      PropertyStar C (256*d) d ∧ PropertyStar (binaryDual C) (256*d) d := by
  apply exists_code_dual_propertyStar (256*d) (256*d) d (16*d)
  · omega
  · simp; omega
  · simp; omega
  · omega
  · omega
  · exact (hammingBall_length_1024 d).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Two codes of the requested distinct complementary rates with simultaneous
primal and dual Property (*). Honest product expansion remains a separate goal. -/
theorem exists_complementary_pair_propertyStar (d : ℕ) (hd : 1 ≤ d) :
    ∃ CA CB : Submodule F2 (Fin (1024*d) → F2),
      Module.finrank F2 CA = 256*d ∧ Module.finrank F2 CB = 768*d ∧
      PropertyStar CA (256*d) d ∧ PropertyStar CB (256*d) d ∧
      PropertyStar (binaryDual CA) (256*d) d ∧ PropertyStar (binaryDual CB) (256*d) d := by
  obtain ⟨CA, hA, hAs, hAds⟩ := exists_quarter_code_dual_propertyStar d hd
  obtain ⟨D, hD, hDs, hDds⟩ := exists_quarter_code_dual_propertyStar d hd
  refine ⟨CA, binaryDual D, hA, ?_, hAs, hDds, hAds, ?_⟩
  · rw [binaryDual_finrank, hD, Fintype.card_fin]; omega
  · simpa only [binaryDual_involutive] using hDs

end FractionalDimension.KPExistence
