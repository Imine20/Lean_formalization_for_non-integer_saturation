import FractionalDimension.KPGrassmannian

namespace FractionalDimension.KPFixedDimension
open GKDistance GKLocalExistence KPGrassmannian
open scoped BigOperators
variable {K : Type*} [Fintype K]

/-- The uniform fixed-dimensional ensemble, represented as a finite set. -/
noncomputable def containingCodes (W : Submodule F2 (K → F2)) (u : ℕ) :
    Finset (Submodule F2 (K → F2)) := by
  classical
  exact (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).filter (fun C => W ≤ C)

/-- Orthogonal complementation reverses containment. -/
theorem dual_le_dual_iff (W C : Submodule F2 (K → F2)) :
    binaryDual C ≤ binaryDual W ↔ W ≤ C := by
  constructor
  · intro h x hx
    rw [← binaryDual_involutive C]
    intro y hy
    simpa only [mul_comm] using (h hy) x hx
  · intro h y hy x hx
    exact hy x (h hx)

/-- Exact containment count in the fixed-dimensional ensemble, by duality. -/
theorem containingCodes_card (W : Submodule F2 (K → F2)) (u : ℕ)
    (hu : u ≤ Fintype.card K) :
    (containingCodes W u).card = (subspacesWithin (binaryDual W) (Fintype.card K - u)).card := by
  classical
  apply Finset.card_bij (fun C _ => binaryDual C)
  · intro C hC
    have hh : Module.finrank F2 C = u ∧ W ≤ C := by
      simpa [containingCodes, subspacesWithin] using hC
    simpa [subspacesWithin, binaryDual_finrank, hh.1] using (dual_le_dual_iff W C).mpr hh.2
  · intro C hC D hD he
    exact (Function.Involutive.injective binaryDual_involutive) he
  · intro D hD
    have hh : D ≤ binaryDual W ∧ Module.finrank F2 D = Fintype.card K - u := by
      simpa [subspacesWithin] using hD
    refine ⟨binaryDual D, ?_, binaryDual_involutive D⟩
    have hd : Module.finrank F2 (binaryDual D) = u := by
      rw [binaryDual_finrank, hh.2, Nat.sub_sub_self hu]
    have hl : W ≤ binaryDual D := by
      apply (dual_le_dual_iff W (binaryDual D)).mp
      simpa only [binaryDual_involutive] using hh.1
    simpa [containingCodes, subspacesWithin, hd] using hl

/-- Multiplying a smaller binary Grassmannian by the expected power of two
never exceeds the larger one. This avoids loss of a dimension-dependent factor. -/
theorem grassmannian_scaled_mono (m n k : ℕ) (hm : m ≤ n) (hk : k ≤ m) :
    (subspacesWithin (⊤ : Submodule F2 (Fin m → F2)) k).card * 2 ^ ((n-m)*k) ≤
      (subspacesWithin (⊤ : Submodule F2 (Fin n → F2)) k).card := by
  have hp : 0 < ∏ i : Fin k, (2 ^ k - 2 ^ i.val) :=
    (by positivity : 0 < (2 : ℕ) ^ ((k-1)*k)).trans_le (binary_bases_lower k)
  apply Nat.le_of_mul_le_mul_right (c := ∏ i : Fin k, (2 ^ k - 2 ^ i.val)) _ hp
  rw [Nat.mul_right_comm, grassmannian_mul_bases k (by simpa using hk),
    grassmannian_mul_bases k (by simpa using hk.trans hm)]
  simp only [Fintype.card_fin]
  have he : (2 : ℕ) ^ ((n-m)*k) = ∏ _i : Fin k, 2 ^ (n-m) := by simp [← pow_mul]
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _; exact Nat.zero_le _
  · intro i _
    have hi : (2 : ℕ)^i.val ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : (2 : ℕ)^n = 2^m * 2^(n-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
    have hpos : 1 ≤ (2 : ℕ)^(n-m) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.sub_mul, ← hpow]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ (by positivity)) _

/-- Duality is a bijection of the two complementary fixed-dimension ensembles. -/
theorem complementary_ensemble_card (u : ℕ) (hu : u ≤ Fintype.card K) :
    (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card =
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) (Fintype.card K-u)).card := by
  have hb : binaryDual (⊥ : Submodule F2 (K → F2)) = ⊤ := by
    ext x
    simp [binaryDual]
  simpa [containingCodes, hb] using containingCodes_card (⊥ : Submodule F2 (K → F2)) u hu

/-- Exact-power containment bound for a uniform fixed-dimensional binary code.
The factor is independent of the choice of W and has no dimension-dependent loss. -/
theorem containingCodes_scaled_le (W : Submodule F2 (K → F2)) (u : ℕ)
    (hu : u ≤ Fintype.card K) :
    (containingCodes W u).card * 2 ^ (Module.finrank F2 W * (Fintype.card K-u)) ≤
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
  classical
  by_cases hw : Module.finrank F2 W ≤ u
  · rw [containingCodes_card W u hu, subspacesWithin_card (binaryDual W),
      complementary_ensemble_card u hu,
      subspacesWithin_card (⊤ : Submodule F2 (K → F2))]
    have hd : Module.finrank F2 W ≤ Fintype.card K := by simpa using W.finrank_le
    rw [binaryDual_finrank]
    have hn : Module.finrank F2 (⊤ : Submodule F2 (K → F2)) = Fintype.card K := by simp
    rw [hn]
    simpa only [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Nat.sub_sub_self hd] using
      grassmannian_scaled_mono (Fintype.card K - Module.finrank F2 W) (Fintype.card K)
        (Fintype.card K-u) (by omega) (by omega)
  · have he : containingCodes W u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hC
      have hh : Module.finrank F2 C = u ∧ W ≤ C := by
        simpa [containingCodes, subspacesWithin] using hC
      exact hw ((Submodule.finrank_mono hh.2).trans_eq hh.1)
    simp [he]

/-- The prescribed-dimensional ensemble is nonempty at every admissible dimension. -/
theorem ensemble_card_pos (u : ℕ) (hu : u ≤ Fintype.card K) :
    0 < (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
  classical
  obtain ⟨W, hW, hd⟩ := exists_subspace_dim (⊤ : Submodule F2 (K → F2)) u (by simpa using hu)
  apply Finset.card_pos.mpr
  exact ⟨W, by simpa [subspacesWithin] using hd⟩

/-- Uniform containment probability as a rational fraction of actual subspaces. -/
theorem containingCodes_fraction_le (W : Submodule F2 (K → F2)) (u : ℕ)
    (hu : u ≤ Fintype.card K) :
    ((containingCodes W u).card : ℚ) /
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card ≤
        1 / (2 : ℚ) ^ (Module.finrank F2 W * (Fintype.card K-u)) := by
  have h := containingCodes_scaled_le W u hu
  have hp : (0 : ℚ) < (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card :=
    by exact_mod_cast ensemble_card_pos u hu
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (show ((containingCodes W u).card * 2 ^ (Module.finrank F2 W * (Fintype.card K-u)) : ℚ) ≤
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card by exact_mod_cast h)

end FractionalDimension.KPFixedDimension
