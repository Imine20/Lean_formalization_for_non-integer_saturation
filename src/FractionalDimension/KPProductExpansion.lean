import FractionalDimension.KPExpansionWeightRegimes
import FractionalDimension.KPHighRankIndependentExistence

namespace FractionalDimension.KPProductExpansion
open GKDistance GKLocalExistence

 theorem colSpan_finrank_eq_rank {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → F2) :
    Module.finrank F2 (KPLowRankIntersection.colSpan x) = Matrix.rank x := by
  exact (KPHighRankIndependent.rank_eq_columnSpan x).symm

 theorem small_weight_threshold (d w : ℕ) (h : 16*w ≤ d*d) : w ≤ d^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  nlinarith

 theorem goodPair_productExpansion (d : ℕ) (hd : 1 ≤ d)
    (CA CB : Submodule F2 (Fin (1024*d) → F2))
    (h : KPHighRankIndependent.GoodPair d CA CB) :
    ProductExpansion CA CB (1/33554432) (1024*d : ℕ) ∧
    ProductExpansion (binaryDual CA) (binaryDual CB) (1/33554432) (1024*d : ℕ) := by
  rcases h with ⟨_,_,hA,hB,hAd,hBd,hp,hq⟩
  constructor
  · apply KPExpansionWeightRegimes.productExpansion_of_high_rank_exclusion d hd CA CB hA hB
    intro x hx hw
    rw [colSpan_finrank_eq_rank]
    exact hp x hx (small_weight_threshold d _ hw)
  · apply KPExpansionWeightRegimes.productExpansion_of_high_rank_exclusion d hd _ _ hAd hBd
    intro x hx hw
    rw [colSpan_finrank_eq_rank]
    exact hq x hx (small_weight_threshold d _ hw)

 def all4PropertyStar (d : ℕ) (CA CB : Submodule F2 (Fin (1024*d) → F2)) : Prop :=
    PropertyStar CA (256*d) d ∧ PropertyStar CB (256*d) d ∧
    PropertyStar (binaryDual CA) (256*d) d ∧ PropertyStar (binaryDual CB) (256*d) d

 theorem exists_productExpansion_pair (d : ℕ) (hd : 1 ≤ d) :
    ∃ CA CB : Submodule F2 (Fin (1024*d) → F2),
    Module.finrank F2 CA = 256*d ∧ Module.finrank F2 CB = 768*d ∧
    all4PropertyStar d CA CB ∧
    ProductExpansion CA CB (1/33554432) (1024*d : ℕ) ∧
    ProductExpansion (binaryDual CA) (binaryDual CB) (1/33554432) (1024*d : ℕ) := by
  obtain ⟨CA,CB,h⟩ := KPHighRankIndependent.exists_good_pair d hd
  obtain ⟨hp,hq⟩ := goodPair_productExpansion d hd CA CB h
  exact ⟨CA,CB,h.1,h.2.1,⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩,hp,hq⟩

 theorem uniform_productExpansion_exists :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 ∧ ∀ d : ℕ, 1 ≤ d →
    ∃ CA CB : Submodule F2 (Fin (1024*d) → F2),
    Module.finrank F2 CA = 256*d ∧ Module.finrank F2 CB = 768*d ∧
    all4PropertyStar d CA CB ∧
    ProductExpansion CA CB rho (1024*d : ℕ) ∧
    ProductExpansion (binaryDual CA) (binaryDual CB) rho (1024*d : ℕ) := by
  exact ⟨1/33554432, by norm_num, by norm_num, exists_productExpansion_pair⟩

 theorem exists_localExpansionInputs (d : ℕ) (hd : 1 ≤ d) :
    ∃ CA CB : Submodule F2 (Fin (1024*d) → F2),
    Module.finrank F2 CA = 256*d ∧ Module.finrank F2 CB = 768*d ∧
    all4PropertyStar d CA CB ∧ LocalExpansionInputs CA CB (1/33554432) (1024*d) := by
  obtain ⟨CA,CB,ha,hb,hs,hp,hq⟩ := exists_productExpansion_pair d hd
  exact ⟨CA,CB,ha,hb,hs,⟨by simp,by simp,by norm_num,by omega,hp,hq⟩⟩

end FractionalDimension.KPProductExpansion
