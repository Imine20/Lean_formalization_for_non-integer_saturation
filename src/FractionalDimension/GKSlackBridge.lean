import FractionalDimension.GKSlackSpectral
import FractionalDimension.GKSlackDualWeight
import FractionalDimension.GKSlackDistance
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

theorem slack_feasible_distanceAtLeast
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K alpha la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (hf : SeedSpectralSlack.Feasible rho Delta K alpha)
    : (code a b p q u v r z hA hB).DistanceAtLeast
      ⌈alpha*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2)⌉₊ := by
  rcases hf with ⟨ha,ha1,hac,has,had⟩
  exact slack_ordinary_distanceAtLeast a b p q u v r z hA hB CA CB hu hv hr hz rho Delta H
    K alpha la lb C hK ha ha1 hac hla hlb has had

theorem slack_selected_distanceAtLeast
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (K la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hK : 1 ≤ K) (hr1 : rho ≤ 1)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (hdegree : (2:ℝ)^32*K^4 ≤ rho^6*Delta)
    : (code a b p q u v r z hA hB).DistanceAtLeast
      ⌈(SeedSpectralSlack.selectedAlpha rho K)*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2)⌉₊ := by
  rcases SeedSpectralSlack.feasible_of_degree_slack rho Delta K H.rho_pos hr1 hK hdegree with
    ⟨ha,ha1,hac,has,had⟩
  exact slack_ordinary_distanceAtLeast a b p q u v r z hA hB CA CB hu hv hr hz rho Delta H
    K (SeedSpectralSlack.selectedAlpha rho K) la lb C hK ha ha1 hac hla hlb has had

theorem slack_almostRamanujan_distanceAtLeast
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (hu : Submodule.span F2 (Set.range u) = CA)
    (hv : Submodule.span F2 (Set.range v) = CB)
    (hr : Submodule.span F2 (Set.range r) = binaryDual CA)
    (hz : Submodule.span F2 (Set.range z) = binaryDual CB)
    (rho : ℝ) (Delta : ℕ) (H : LocalExpansionInputs CA CB rho Delta)
    (epsilon la lb : ℝ) (C : CayleyExpansionInputs a b p q Delta la lb)
    (hr1 : rho ≤ 1) (heps : 0 ≤ epsilon) (_hepsSmall : epsilon < 1/8)
    (hla : la ≤ 2*(Delta:ℝ)^(1/2+epsilon))
    (hlb : lb ≤ 2*(Delta:ℝ)^(1/2+epsilon))
    (hpower : (2:ℝ)^32/rho^6 ≤ (Delta:ℝ)^(1-8*epsilon))
    : (code a b p q u v r z hA hB).DistanceAtLeast
      ⌈(SeedSpectralSlack.selectedAlpha rho ((Delta:ℝ)^(2*epsilon)))*rho^2/(4*Delta)*((Fintype.card G : ℝ)*Delta^2)⌉₊ := by
  have hD : (1:ℝ) ≤ Delta := by exact_mod_cast H.degree_pos
  have hDp : (0:ℝ) < Delta := by linarith
  have hK : 1 ≤ (Delta:ℝ)^(2*epsilon) := Real.one_le_rpow hD (by linarith)
  exact slack_selected_distanceAtLeast a b p q u v r z hA hB CA CB hu hv hr hz rho Delta H
    ((Delta:ℝ)^(2*epsilon)) la lb C hK hr1
    (slack_spectral_square _ _ _ hDp C.spectralA.1 hla)
    (slack_spectral_square _ _ _ hDp C.spectralB.1 hlb)
    (SeedSpectralSlack.degree_slack_of_power rho Delta epsilon H.rho_pos hDp hpower)

end

theorem slack_coefficient_pos (rho Delta K : ℝ) (hr : 0 < rho) (hd : 0 < Delta)
    (hK : 1 ≤ K) : 0 < SeedSpectralSlack.selectedAlpha rho K*rho^2/(4*Delta) := by
  unfold SeedSpectralSlack.selectedAlpha
  positivity
end FractionalDimension.GKDistance
