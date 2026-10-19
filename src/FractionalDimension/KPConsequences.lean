import FractionalDimension.KPExistence

namespace FractionalDimension.KPConsequences
open GKDistance GKLocalExistence KPExistence

/-- The constructed Property (*) witnesses have actual relative distance
strictly greater than 1/1024, simultaneously in both codes and both duals.
No distance assertion is a hypothesis. ProductExpansion is not concluded. -/
theorem exists_complementary_pair_distance (d : ℕ) (hd : 1 ≤ d) :
    ∃ CA CB : Submodule F2 (Fin (1024*d) → F2),
      Module.finrank F2 CA = (1024*d)/4 ∧
      Module.finrank F2 CB = 1024*d-(1024*d)/4 ∧
      PropertyStar CA (256*d) d ∧ PropertyStar CB (256*d) d ∧
      PropertyStar (binaryDual CA) (256*d) d ∧ PropertyStar (binaryDual CB) (256*d) d ∧
      ∀ C : Submodule F2 (Fin (1024*d) → F2),
        (C = CA ∨ C = CB ∨ C = binaryDual CA ∨ C = binaryDual CB) →
        ∀ x ∈ C, x ≠ 0 → d < weight x := by
  obtain ⟨CA, CB, hA, hB, hAs, hBs, hAds, hBds⟩ := exists_complementary_pair_propertyStar d hd
  refine ⟨CA, CB, by omega, by omega, hAs, hBs, hAds, hBds, ?_⟩
  intro C hC x hx hne
  have hs : PropertyStar C (256*d) d := by
    rcases hC with h | h | h | h
    · simpa only [h] using hAs
    · simpa only [h] using hBs
    · simpa only [h] using hAds
    · simpa only [h] using hBds
  exact propertyStar_distance C (256*d) d (by omega) hs x hx hne

end FractionalDimension.KPConsequences
