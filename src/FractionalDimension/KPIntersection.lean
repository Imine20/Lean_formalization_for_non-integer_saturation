import FractionalDimension.KPFixedDimension

namespace FractionalDimension.KPIntersection
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension
open scoped BigOperators
variable {K : Type*} [Fintype K]
noncomputable local instance : DecidableEq (Submodule F2 (K → F2)) := Classical.decEq _

/-- Bad intersections in the uniform fixed-dimensional ensemble itself. -/
noncomputable def intersectionCodes (V : Submodule F2 (K → F2)) (u k : ℕ) :
    Finset (Submodule F2 (K → F2)) := by
  classical
  exact (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).filter
    (fun C => k ≤ Module.finrank F2 (C ⊓ V : Submodule F2 (K → F2)))

/-- The intersection event is covered by fixed-subspace containment events. -/
theorem intersectionCodes_subset (V : Submodule F2 (K → F2)) (u k : ℕ) :
    intersectionCodes V u k ⊆ (subspacesWithin V k).biUnion (fun W => containingCodes W u) := by
  classical
  intro C hC
  have hh : Module.finrank F2 C = u ∧ k ≤ Module.finrank F2 (C ⊓ V : Submodule F2 (K → F2)) := by
    simpa [intersectionCodes, subspacesWithin] using hC
  obtain ⟨W, hW, hd⟩ := exists_subspace_dim (C ⊓ V) k hh.2
  apply Finset.mem_biUnion.mpr
  refine ⟨W, ?_, ?_⟩
  · simpa [subspacesWithin] using (show W ≤ V ∧ Module.finrank F2 W = k from ⟨hW.trans inf_le_right, hd⟩)
  · simpa [containingCodes, subspacesWithin, hh.1] using hW.trans inf_le_left

/-- Fixed-dimensional intersection bound, with all denominators cleared. -/
theorem intersectionCodes_scaled_le (V : Submodule F2 (K → F2)) (u k : ℕ)
    (hu : u ≤ Fintype.card K) :
    (intersectionCodes V u k).card * 2 ^ (k*(Fintype.card K-u)) ≤
      (subspacesWithin V k).card * (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
  classical
  calc
    _ ≤ ((subspacesWithin V k).biUnion (fun W => containingCodes W u)).card *
        2 ^ (k*(Fintype.card K-u)) := Nat.mul_le_mul_right _ (Finset.card_le_card (intersectionCodes_subset V u k))
    _ ≤ (∑ W ∈ subspacesWithin V k, (containingCodes W u).card) *
        2 ^ (k*(Fintype.card K-u)) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ W ∈ subspacesWithin V k, (containingCodes W u).card *
        2 ^ (k*(Fintype.card K-u)) := Finset.sum_mul _ _ _
    _ ≤ ∑ _W ∈ subspacesWithin V k, (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
      apply Finset.sum_le_sum
      intro W hW
      have hd : Module.finrank F2 W = k :=
        (show W ≤ V ∧ Module.finrank F2 W = k by simpa [subspacesWithin] using hW).2
      simpa [hd] using containingCodes_scaled_le W u hu
    _ = _ := by simp

/-- Rational probability bound for a uniform u-dimensional code. -/
theorem intersectionCodes_fraction_le (V : Submodule F2 (K → F2)) (u k : ℕ)
    (hu : u ≤ Fintype.card K) (hk : k ≤ Module.finrank F2 V) :
    ((intersectionCodes V u k).card : ℚ) /
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card ≤
        (2 : ℚ)^((Module.finrank F2 V-k+1)*k) / (2 : ℚ)^(k*(Fintype.card K-u)) := by
  have h := (intersectionCodes_scaled_le V u k hu).trans
    (Nat.mul_le_mul_right _ (subspacesWithin_card_le V k hk))
  have hp : (0 : ℚ) < (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card :=
    by exact_mod_cast ensemble_card_pos u hu
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  exact_mod_cast h

end FractionalDimension.KPIntersection
