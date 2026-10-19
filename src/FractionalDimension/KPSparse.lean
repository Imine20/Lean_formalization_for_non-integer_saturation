import FractionalDimension.KPIntersection

namespace FractionalDimension.KPSparse
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection
open scoped BigOperators
variable {K : Type*} [Fintype K]
noncomputable local instance : DecidableEq (Submodule F2 (K → F2)) := Classical.decEq _

/-- Actual fixed-dimensional codes failing a sparse test of dimension m. -/
noncomputable def sparseBadDimension (u m t : ℕ) : Finset (Submodule F2 (K → F2)) :=
  (sparseSubspaces m t).biUnion (fun V => intersectionCodes V u ((m+1)/2))

/-- Sparse union bound in the uniform fixed-dimensional ensemble. -/
theorem sparseBadDimension_scaled_le (u m t : ℕ) (hu : u ≤ Fintype.card K) :
    (sparseBadDimension (K := K) u m t).card * 2 ^ (((m+1)/2)*(Fintype.card K-u)) ≤
      (hammingBall (K := K) t).card ^ m * 2 ^ ((m-(m+1)/2+1)*((m+1)/2)) *
        (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
  classical
  let k := (m+1)/2
  have hk : k ≤ m := by dsimp [k]; omega
  calc
    _ ≤ (∑ V ∈ sparseSubspaces (K := K) m t, (intersectionCodes V u k).card) *
        2 ^ (k*(Fintype.card K-u)) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ V ∈ sparseSubspaces (K := K) m t, (intersectionCodes V u k).card *
        2 ^ (k*(Fintype.card K-u)) := Finset.sum_mul _ _ _
    _ ≤ ∑ _V ∈ sparseSubspaces (K := K) m t,
        2 ^ ((m-k+1)*k) * (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
      apply Finset.sum_le_sum
      intro V hV
      have hd : Module.finrank F2 V = m := by
        have hv := (Finset.mem_filter.mp hV).1
        simpa [subspacesWithin] using hv
      exact (intersectionCodes_scaled_le V u k hu).trans
        (Nat.mul_le_mul_right _ (by simpa [hd] using subspacesWithin_card_le V k (by omega)))
    _ = (sparseSubspaces (K := K) m t).card *
        (2 ^ ((m-k+1)*k) * (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card) := by simp
    _ ≤ _ := by
      simpa [k, Nat.mul_assoc] using Nat.mul_le_mul_right
        (2 ^ ((m-k+1)*k) * (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card)
        (sparseSubspaces_card_le (K := K) m t)

/-- Rational failure probability, still using the exact binary Hamming ball. -/
theorem sparseBadDimension_fraction_le (u m t : ℕ) (hu : u ≤ Fintype.card K) :
    ((sparseBadDimension (K := K) u m t).card : ℚ) /
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card ≤
    ((hammingBall (K := K) t).card : ℚ)^m * (2 : ℚ)^((m-(m+1)/2+1)*((m+1)/2)) /
      (2 : ℚ)^(((m+1)/2)*(Fintype.card K-u)) := by
  have hp : (0 : ℚ) < (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card :=
    by exact_mod_cast ensemble_card_pos u hu
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  exact_mod_cast sparseBadDimension_scaled_le (K := K) u m t hu

/-- All sparse test dimensions from one through r. -/
noncomputable def propertyStarBad (u r t : ℕ) : Finset (Submodule F2 (K → F2)) :=
  (Finset.Icc 1 r).biUnion (fun m => sparseBadDimension u m t)

/-- This finite bad event is exactly failure of the concrete uploaded property star. -/
theorem mem_propertyStarBad (C : Submodule F2 (K → F2)) (u r t : ℕ) :
    C ∈ propertyStarBad u r t ↔ Module.finrank F2 C = u ∧ ¬ PropertyStar C r t := by
  classical
  constructor
  · intro h
    obtain ⟨m, hm, hC⟩ := Finset.mem_biUnion.mp h
    obtain ⟨V, hV, hCV⟩ := Finset.mem_biUnion.mp hC
    have hd : Module.finrank F2 V = m := by
      simpa [subspacesWithin] using (Finset.mem_filter.mp hV).1
    have hs : SparseSubspace V t := (Finset.mem_filter.mp hV).2
    have hh : Module.finrank F2 C = u ∧ (m+1)/2 ≤ Module.finrank F2 (C ⊓ V : Submodule F2 (K → F2)) := by
      simpa [intersectionCodes, subspacesWithin] using hCV
    refine ⟨hh.1, ?_⟩
    intro hc
    have hb := hc V hs (by have := (Finset.mem_Icc.mp hm).1; omega)
      (by have := (Finset.mem_Icc.mp hm).2; omega)
    omega
  · rintro ⟨hd, hn⟩
    simp only [PropertyStar, not_forall] at hn
    obtain ⟨V, hs, hlo, hhi, hn⟩ := hn
    apply Finset.mem_biUnion.mpr
    refine ⟨Module.finrank F2 V, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨V, ?_, ?_⟩
    · simp [sparseSubspaces, subspacesWithin, hs]
    · have hi : (Module.finrank F2 V+1)/2 ≤ Module.finrank F2 (C ⊓ V : Submodule F2 (K → F2)) := by omega
      simpa [intersectionCodes, subspacesWithin, hd] using hi

end FractionalDimension.KPSparse
