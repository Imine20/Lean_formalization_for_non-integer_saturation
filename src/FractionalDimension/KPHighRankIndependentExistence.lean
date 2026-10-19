import FractionalDimension.KPHighRankIndependentDual
import FractionalDimension.KPExistence

namespace FractionalDimension.KPHighRankIndependent
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection
  KPSparse KPPropertyStar KPHamming
variable {K : Type*} [Fintype K]

noncomputable def starBadCode (u r t : ℕ) : Finset (Submodule F2 (K → F2)) := by
  classical
  exact (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).filter
    (fun C => ¬ PropertyStar C r t ∨ ¬ PropertyStar (binaryDual C) r t)

/-- Two actual primal/dual PropertyStar failures, in a single fixed-dimensional
ensemble, with a concrete bound derived from the frozen exponential estimate. -/
theorem starBadCode_scaled (d u : ℕ) (hd : 1 ≤ d)
    (hu : u ≤ 1024*d) (hlo : 256*d ≤ u) (hhi : u ≤ 768*d) :
    8 * (starBadCode (K := Fin (1024*d)) u (256*d) d).card ≤
      (subspacesWithin (⊤ : Submodule F2 (Fin (1024*d) → F2)) u).card := by
  classical
  let S := subspacesWithin (⊤ : Submodule F2 (Fin (1024*d) → F2)) u
  let A := propertyStarBad (K := Fin (1024*d)) u (256*d) d
  let B := (propertyStarBad (K := Fin (1024*d)) (1024*d-u) (256*d) d).image binaryDual
  have hp : (0:ℚ) < S.card := by exact_mod_cast ensemble_card_pos u (by simpa using hu)
  have hnum : (2:ℚ)/(2:ℚ)^(16*d) ≤ 1/16 := by
    have he : 5 ≤ 16*d := by omega
    have hh : (2:ℚ)^5 ≤ (2:ℚ)^(16*d) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) he
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num at hh ⊢
    linarith
  have hball : (hammingBall (K := Fin (1024*d)) d).card ≤ 2^(16*d) :=
    (hammingBall_length_1024 d).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hA : (A.card:ℚ) ≤ S.card/16 := by
    have h := (propertyStarBad_fraction_le_exponential (K := Fin (1024*d)) u (256*d) d (16*d)
      (by omega) (by simpa using hu) (by simp only [Fintype.card_fin] <;> omega) (by omega) hball).trans hnum
    have hh := (div_le_iff₀ hp).mp h
    dsimp [A, S] at *
    linarith
  have hB : (B.card:ℚ) ≤ S.card/16 := by
    have h := (propertyStarBad_fraction_le_exponential (K := Fin (1024*d)) (1024*d-u) (256*d) d (16*d)
      (by omega) (by simp only [Fintype.card_fin] <;> omega) (by simp only [Fintype.card_fin] <;> omega) (by omega) hball).trans hnum
    have he := complementary_ensemble_card (K := Fin (1024*d)) u (by simpa using hu)
    simp only [Fintype.card_fin] at he
    rw [← he] at h
    have hh := (div_le_iff₀ hp).mp h
    have hi : B.card ≤ (propertyStarBad (K := Fin (1024*d)) (1024*d-u) (256*d) d).card := Finset.card_image_le
    have hi' : (B.card:ℚ) ≤ (propertyStarBad (K := Fin (1024*d)) (1024*d-u) (256*d) d).card := by exact_mod_cast hi
    linarith
  have hc : starBadCode (K := Fin (1024*d)) u (256*d) d ⊆ A ∪ B := by
    intro C hC
    have hh := Finset.mem_filter.mp hC
    have hdim : Module.finrank F2 C = u := by simpa [subspacesWithin] using hh.1
    rcases hh.2 with h | h
    · exact Finset.mem_union_left _ ((mem_propertyStarBad C u (256*d) d).mpr ⟨hdim,h⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨binaryDual C, ?_, binaryDual_involutive C⟩
      apply (mem_propertyStarBad _ _ _ _).mpr
      exact ⟨by rw [binaryDual_finrank, hdim, Fintype.card_fin], h⟩
  have hcard := (Finset.card_le_card hc).trans (Finset.card_union_le A B)
  have hcard' : ((starBadCode (K := Fin (1024*d)) u (256*d) d).card:ℚ) ≤ A.card+B.card := by exact_mod_cast hcard
  have hh : (8:ℚ)*(starBadCode (K := Fin (1024*d)) u (256*d) d).card ≤ S.card := by linarith
  exact_mod_cast hh

/-- Good pairs are genuine binary subspaces of the two distinct exact rates.
The high-rank exclusion is stated directly for every actual matrix. -/
def GoodPair (d : ℕ) (CA CB : Submodule F2 (Fin (1024*d) → F2)) : Prop :=
  Module.finrank F2 CA = 256*d ∧ Module.finrank F2 CB = 768*d ∧
  PropertyStar CA (256*d) d ∧ PropertyStar CB (256*d) d ∧
  PropertyStar (binaryDual CA) (256*d) d ∧ PropertyStar (binaryDual CB) (256*d) d ∧
  (∀ M : Fin (1024*d) → Fin (1024*d) → F2,
    M ∈ colSpace CA ⊔ rowSpace CB → gridWeight M ≤ d^2/4 → Matrix.rank M ≤ 256*d) ∧
  (∀ M : Fin (1024*d) → Fin (1024*d) → F2,
    M ∈ colSpace (binaryDual CA) ⊔ rowSpace (binaryDual CB) →
      gridWeight M ≤ d^2/4 → Matrix.rank M ≤ 256*d)

/-- Six failures leave a nonempty subset of the actual independent pair ensemble.
No deterministic low-rank decomposition or ProductExpansion is used here. -/
theorem exists_good_pair (d : ℕ) (hd : 1 ≤ d) :
    ∃ CA CB : Submodule F2 (Fin (1024*d) → F2), GoodPair d CA CB := by
  classical
  let A := subspacesWithin (⊤ : Submodule F2 (Fin (1024*d) → F2)) (256*d)
  let B := subspacesWithin (⊤ : Submodule F2 (Fin (1024*d) → F2)) (768*d)
  let S := pairEnsemble (I := Fin (1024*d)) (J := Fin (1024*d)) (256*d) (768*d)
  let X := (starBadCode (K := Fin (1024*d)) (256*d) (256*d) d).product B ∪
    A.product (starBadCode (K := Fin (1024*d)) (768*d) (256*d) d)
  let H := highRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)
  let D := dualHighRankBad (1024*d) (256*d) (768*d) (256*d) (d^2/4)
  have hA := starBadCode_scaled d (256*d) hd (by omega) (by omega) (by omega)
  have hB := starBadCode_scaled d (768*d) hd (by omega) (by omega) (by omega)
  have hX : 4*X.card ≤ S.card := by
    have hc := Finset.card_union_le
      ((starBadCode (K := Fin (1024*d)) (256*d) (256*d) d).product B)
      (A.product (starBadCode (K := Fin (1024*d)) (768*d) (256*d) d))
    simp only [product_card] at hc
    have ha := Nat.mul_le_mul_right B.card hA
    have hb := Nat.mul_le_mul_left A.card hB
    change 4*X.card ≤ (A.product B).card
    rw [product_card]
    change X.card ≤ _ at hc
    dsimp [A, B] at *
    nlinarith
  have hH : 8*H.card ≤ S.card := primal_failure_scaled d hd
  have hD : 8*D.card ≤ S.card := dual_failure_scaled d hd
  have hp : 0 < S.card := by
    change 0 < (A.product B).card
    rw [product_card]
    exact Nat.mul_pos (ensemble_card_pos (K := Fin (1024*d)) (256*d) (by simp; omega))
      (ensemble_card_pos (K := Fin (1024*d)) (768*d) (by simp; omega))
  have hbad : (X ∪ H ∪ D).card < S.card := by
    have h1 := Finset.card_union_le X H
    have h2 := Finset.card_union_le (X ∪ H) D
    omega
  have hout : ¬ S ⊆ X ∪ H ∪ D := by
    intro h
    exact (not_lt_of_ge (Finset.card_le_card h)) hbad
  obtain ⟨p, hpS, hpbad⟩ := Finset.not_subset.mp hout
  have hdim : Module.finrank F2 p.1 = 256*d ∧ Module.finrank F2 p.2 = 768*d := by
    simpa [S, pairEnsemble, subspacesWithin] using hpS
  have hnotX : p ∉ X := fun h => hpbad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnotH : p ∉ H := fun h => hpbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnotD : p ∉ D := fun h => hpbad (Finset.mem_union_right _ h)
  have hpAB : p.1 ∈ A ∧ p.2 ∈ B := Finset.mem_product.mp hpS
  have hstarA : PropertyStar p.1 (256*d) d ∧ PropertyStar (binaryDual p.1) (256*d) d := by
    by_contra h
    have hh : ¬ PropertyStar p.1 (256*d) d ∨ ¬ PropertyStar (binaryDual p.1) (256*d) d := by tauto
    apply hnotX
    exact Finset.mem_union_left _ (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hpAB.1, hh⟩, hpAB.2⟩)
  have hstarB : PropertyStar p.2 (256*d) d ∧ PropertyStar (binaryDual p.2) (256*d) d := by
    by_contra h
    have hh : ¬ PropertyStar p.2 (256*d) d ∨ ¬ PropertyStar (binaryDual p.2) (256*d) d := by tauto
    apply hnotX
    exact Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨hpAB.1, Finset.mem_filter.mpr ⟨hpAB.2, hh⟩⟩)
  refine ⟨p.1, p.2, hdim.1, hdim.2, hstarA.1, hstarB.1, hstarA.2, hstarB.2, ?_, ?_⟩
  · intro M hm hw
    by_contra hr
    exact hnotH (Finset.mem_filter.mpr ⟨hpS, M, by omega, hw, hm⟩)
  · intro M hm hw
    by_contra hr
    exact hnotD (Finset.mem_filter.mpr ⟨hpS, M, by omega, hw, hm⟩)

end FractionalDimension.KPHighRankIndependent
