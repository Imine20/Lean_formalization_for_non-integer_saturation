import FractionalDimension.KPConsequences
import FractionalDimension.MinimalBasisRows

/-! Actual minimal fully supported local basis matrices, constructed from proved
Property (*) witnesses. This module makes no product-expansion assertion. -/
namespace FractionalDimension.KPLocalRows
open GKDistance GKLocalExistence LocalCodes

/-- Four bases on the original coordinate set, with exactly dim(C) rows. -/
structure LocalRows {n : ℕ}
    (CA CB : Submodule F2 (Fin n → F2)) where
  u : Fin (Module.finrank F2 CA) → Fin n → F2
  v : Fin (Module.finrank F2 CB) → Fin n → F2
  r : Fin (Module.finrank F2 (binaryDual CA)) → Fin n → F2
  z : Fin (Module.finrank F2 (binaryDual CB)) → Fin n → F2
  u_span : Submodule.span F2 (Set.range u) = CA
  v_span : Submodule.span F2 (Set.range v) = CB
  r_span : Submodule.span F2 (Set.range r) = binaryDual CA
  z_span : Submodule.span F2 (Set.range z) = binaryDual CB
  u_minimal : ∀ i, SupportMinimal.IsMinimal CA (u i)
  v_minimal : ∀ i, SupportMinimal.IsMinimal CB (v i)
  r_minimal : ∀ i, SupportMinimal.IsMinimal (binaryDual CA) (r i)
  z_minimal : ∀ i, SupportMinimal.IsMinimal (binaryDual CB) (z i)
  u_full : RowsFullSupport u
  v_full : RowsFullSupport v
  r_full : RowsFullSupport r
  z_full : RowsFullSupport z

theorem LocalRows.orthogonal_A {n : ℕ}
    {CA CB : Submodule F2 (Fin n → F2)} (W : LocalRows CA CB) :
    ∀ ui ri, (∑ i, W.u ui i * W.r ri i) = 0 := by
  intro ui ri
  have hu : W.u ui ∈ CA := W.u_span.le (Submodule.subset_span (Set.mem_range_self ui))
  have hr : W.r ri ∈ binaryDual CA := W.r_span.le (Submodule.subset_span (Set.mem_range_self ri))
  simpa only [mul_comm] using hr (W.u ui) hu

theorem LocalRows.orthogonal_B {n : ℕ}
    {CA CB : Submodule F2 (Fin n → F2)} (W : LocalRows CA CB) :
    ∀ vi zi, (∑ j, W.v vi j * W.z zi j) = 0 := by
  intro vi zi
  have hv : W.v vi ∈ CB := W.v_span.le (Submodule.subset_span (Set.mem_range_self vi))
  have hz : W.z zi ∈ binaryDual CB := W.z_span.le (Submodule.subset_span (Set.mem_range_self zi))
  simpa only [mul_comm] using hz (W.v vi) hv

/-- Construct actual bases from full support of the four actual spaces. -/
theorem localRows_nonempty {n : ℕ}
    (CA CB : Submodule F2 (Fin n → F2))
    (hA : FullSupport CA) (hB : FullSupport CB)
    (hAd : FullSupport (binaryDual CA)) (hBd : FullSupport (binaryDual CB)) :
    Nonempty (LocalRows CA CB) := by
  obtain ⟨u, hu, hmu, hfu⟩ := exists_full_support_minimal_basis_rows CA hA
  obtain ⟨v, hv, hmv, hfv⟩ := exists_full_support_minimal_basis_rows CB hB
  obtain ⟨r, hr, hmr, hfr⟩ := exists_full_support_minimal_basis_rows (binaryDual CA) hAd
  obtain ⟨z, hz, hmz, hfz⟩ := exists_full_support_minimal_basis_rows (binaryDual CB) hBd
  exact ⟨⟨u, v, r, z, hu, hv, hr, hz, hmu, hmv, hmr, hmz, hfu, hfv, hfr, hfz⟩⟩

/-- Excluding the genuine weight-one dual obstruction gives all four supports. -/
theorem four_fullSupport_of_distance {n d : ℕ}
    (CA CB : Submodule F2 (Fin n → F2)) (hd : 1 ≤ d)
    (h : ∀ C : Submodule F2 (Fin n → F2),
      (C = CA ∨ C = CB ∨ C = binaryDual CA ∨ C = binaryDual CB) →
      ∀ x ∈ C, x ≠ 0 → d < weight x) :
    FullSupport CA ∧ FullSupport CB ∧
      FullSupport (binaryDual CA) ∧ FullSupport (binaryDual CB) := by
  have hdelta : (1 : ℝ) < (d + 1 : ℕ) := by exact_mod_cast (by omega : 1 < d + 1)
  have hdist (C : Submodule F2 (Fin n → F2))
      (hC : C = CA ∨ C = CB ∨ C = binaryDual CA ∨ C = binaryDual CB)
      (x : Fin n → F2) (hx : x ∈ C) (hne : x ≠ 0) :
      ((d + 1 : ℕ) : ℝ) ≤ (weight x : ℝ) := by
    exact_mod_cast h C hC x hx hne
  refine ⟨fullSupport_of_dual_distance CA hdelta (hdist _ (Or.inr (Or.inr (Or.inl rfl)))),
    fullSupport_of_dual_distance CB hdelta (hdist _ (Or.inr (Or.inr (Or.inr rfl)))), ?_, ?_⟩
  · apply fullSupport_of_dual_distance (binaryDual CA) hdelta
    intro x hx hne
    rw [binaryDual_involutive] at hx
    exact hdist CA (Or.inl rfl) x hx hne
  · apply fullSupport_of_dual_distance (binaryDual CB) hdelta
    intro x hx hne
    rw [binaryDual_involutive] at hx
    exact hdist CB (Or.inr (Or.inl rfl)) x hx hne

/-- Genuine matrices exist on every allowed length. Dimensions and Property (*)
are conclusions; product expansion remains a separate theorem obligation. -/
theorem exists_local_rows (d : ℕ) (hd : 1 ≤ d) :
    ∃ CA CB : Submodule F2 (Fin (1024 * d) → F2),
      Module.finrank F2 CA = 256 * d ∧
      Module.finrank F2 CB = 768 * d ∧
      Module.finrank F2 (binaryDual CA) = 768 * d ∧
      Module.finrank F2 (binaryDual CB) = 256 * d ∧
      PropertyStar CA (256 * d) d ∧ PropertyStar CB (256 * d) d ∧
      PropertyStar (binaryDual CA) (256 * d) d ∧
      PropertyStar (binaryDual CB) (256 * d) d ∧
      Nonempty (LocalRows CA CB) := by
  obtain ⟨CA, CB, hA, hB, hAs, hBs, hAds, hBds, hdist⟩ :=
    KPConsequences.exists_complementary_pair_distance d hd
  have hAc : Module.finrank F2 CA = 256 * d := by omega
  have hBc : Module.finrank F2 CB = 768 * d := by omega
  have hAdc : Module.finrank F2 (binaryDual CA) = 768 * d := by
    rw [binaryDual_finrank, Fintype.card_fin, hAc]; omega
  have hBdc : Module.finrank F2 (binaryDual CB) = 256 * d := by
    rw [binaryDual_finrank, Fintype.card_fin, hBc]; omega
  obtain ⟨hfA, hfB, hfAd, hfBd⟩ := four_fullSupport_of_distance CA CB hd hdist
  exact ⟨CA, CB, hAc, hBc, hAdc, hBdc, hAs, hBs, hAds, hBds,
    localRows_nonempty CA CB hfA hfB hfAd hfBd⟩

end FractionalDimension.KPLocalRows
