import FractionalDimension.GKLocalFrames

/-! Exact finite Grassmannian enumeration by ordered bases. -/
namespace FractionalDimension.GKLocalExistence
open scoped BigOperators
open GKDistance
variable {K : Type*} [Fintype K]

/-- An independent tuple with the full subspace dimension spans that subspace. -/
theorem span_subtype_eq (U : Submodule F2 (K → F2)) (k : ℕ)
    (hd : Module.finrank F2 U = k) (v : Fin k → U) (hv : LinearIndependent F2 v) :
    Submodule.span F2 (Set.range (fun i => (v i).val)) = U := by
  have hl : Submodule.span F2 (Set.range (fun i => (v i).val)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (v i).property
  apply Submodule.eq_of_le_of_finrank_le hl
  have hi : LinearIndependent F2 (fun i => (v i).val) := by
    simpa [Function.comp_def] using hv.map' U.subtype U.ker_subtype
  rw [finrank_span_eq_card hi, Fintype.card_fin, hd]

/-- The fiber of the span map is the set of ordered bases of the subspace. -/
noncomputable def spanFiberEquiv (U : Submodule F2 (K → F2)) (k : ℕ)
    (hd : Module.finrank F2 U = k) :
    {v : Fin k → (K → F2) // LinearIndependent F2 v ∧ Submodule.span F2 (Set.range v) = U} ≃
      {v : Fin k → U // LinearIndependent F2 v} where
  toFun v :=
    ⟨fun i => ⟨v.val i, v.property.2.le (Submodule.subset_span (Set.mem_range_self i))⟩,
      LinearIndependent.of_comp U.subtype v.property.1⟩
  invFun v := ⟨fun i => (v.val i).val,
    v.property.map' U.subtype U.ker_subtype, span_subtype_eq U k hd v.val v.property⟩
  left_inv v := by apply Subtype.ext; rfl
  right_inv v := by apply Subtype.ext; rfl

/-- Number of binary k-subspaces times number of their ordered bases equals
    the number of independent k-tuples in the ambient binary vector space. -/
theorem grassmannian_mul_bases (k : ℕ) (hk : k ≤ Fintype.card K) :
    (subspacesWithin (⊤ : Submodule F2 (K → F2)) k).card *
        (∏ i : Fin k, (2 ^ k - 2 ^ i.val)) =
      ∏ i : Fin k, (2 ^ Fintype.card K - 2 ^ i.val) := by
  classical
  let S : Finset (Fin k → (K → F2)) := Finset.univ.filter (fun v : Fin k → (K → F2) => LinearIndependent F2 v)
  let T := subspacesWithin (⊤ : Submodule F2 (K → F2)) k
  let f := fun v : Fin k → (K → F2) => Submodule.span F2 (Set.range v)
  have hm : Set.MapsTo f S T := by
    intro v hv
    have hi : LinearIndependent F2 v := by simpa [S] using hv
    have hd : Module.finrank F2 (f v) = k := by simpa [f] using finrank_span_eq_card hi
    simpa [T, subspacesWithin] using hd
  have hsum := Finset.card_eq_sum_card_fiberwise hm
  have hf (U : Submodule F2 (K → F2)) (hU : U ∈ T) :
      (S.filter (fun v => f v = U)).card = ∏ i : Fin k, (2 ^ k - 2 ^ i.val) := by
    have hd : Module.finrank F2 U = k := by simpa [T, subspacesWithin] using hU
    have he : (S.filter (fun v => f v = U)).card =
        Nat.card {v : Fin k → (K → F2) // LinearIndependent F2 v ∧
          Submodule.span F2 (Set.range v) = U} := by
      rw [← Fintype.card_coe (S.filter (fun v => f v = U)), ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun v => by simp [S, f]))
    rw [he, Nat.card_congr (spanFiberEquiv U k hd)]
    have hcount := binary_basisTuple_card U
    rw [hd] at hcount
    exact hcount
  have heS : S.card = ∏ i : Fin k, (2 ^ Fintype.card K - 2 ^ i.val) := by
    have he : S.card = Nat.card {v : Fin k → (K → F2) // LinearIndependent F2 v} := by
      rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun v => by simp [S]))
    rw [he, independentTuple_card (F := F2) (by simpa using hk)]
    simp [F2]
  rw [Finset.sum_congr rfl hf] at hsum
  simpa [heS, T] using hsum.symm

/-- A simple positive lower bound for the number of ordered binary bases. -/
theorem binary_bases_lower (k : ℕ) :
    2 ^ ((k - 1) * k) ≤ ∏ i : Fin k, (2 ^ k - 2 ^ i.val) := by
  by_cases hk : k = 0
  · subst k; simp
  have hki : k = (k - 1) + 1 := by omega
  have hi (i : Fin k) : 2 ^ (k - 1) ≤ 2 ^ k - 2 ^ i.val := by
    have he : 2 ^ k = 2 ^ (k - 1) * 2 := by conv_lhs => rw [hki]; rw [pow_succ]
    have hp : (2 : ℕ) ^ i.val ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k)))
    (f := fun _ => 2 ^ (k - 1)) (g := fun i => 2 ^ k - 2 ^ i.val)
    (fun _ _ => Nat.zero_le _) (fun i _ => hi i)
  simpa [← pow_mul] using hp

/-- Exact integer quotient formula for the binary Grassmannian. -/
theorem grassmannian_card (k : ℕ) (hk : k ≤ Fintype.card K) :
    (subspacesWithin (⊤ : Submodule F2 (K → F2)) k).card =
      (∏ i : Fin k, (2 ^ Fintype.card K - 2 ^ i.val)) /
        (∏ i : Fin k, (2 ^ k - 2 ^ i.val)) := by
  have hp : 0 < ∏ i : Fin k, (2 ^ k - 2 ^ i.val) :=
    (by positivity : 0 < (2 : ℕ) ^ ((k - 1) * k)).trans_le (binary_bases_lower k)
  rw [← grassmannian_mul_bases k hk, Nat.mul_div_cancel _ hp]

/-- A coarse Grassmannian bound sufficient to preserve a negative quadratic
exponent in sparse-intersection estimates; no asymptotic assertion is made. -/
theorem grassmannian_card_le (k : ℕ) (hk : k ≤ Fintype.card K) :
    (subspacesWithin (⊤ : Submodule F2 (K → F2)) k).card ≤
      2 ^ ((Fintype.card K - k + 1) * k) := by
  by_cases hz : k = 0
  · subst k
    have h := grassmannian_mul_bases (K := K) 0 (by omega)
    simpa using h.le
  have hupper : (∏ i : Fin k, (2 ^ Fintype.card K - 2 ^ i.val)) ≤
      2 ^ (Fintype.card K * k) := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => 2 ^ Fintype.card K - 2 ^ i.val)
      (g := fun _ => 2 ^ Fintype.card K)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
    simpa [← pow_mul] using h
  have h := (Nat.mul_le_mul_left
    (subspacesWithin (⊤ : Submodule F2 (K → F2)) k).card (binary_bases_lower k)).trans
      ((grassmannian_mul_bases k hk).le.trans hupper)
  have he : Fintype.card K * k =
      (Fintype.card K - k + 1) * k + (k - 1) * k := by
    have h1 := Nat.sub_add_cancel hk
    have h2 : k - 1 + 1 = k := by omega
    nlinarith
  rw [he, pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

end FractionalDimension.GKLocalExistence
