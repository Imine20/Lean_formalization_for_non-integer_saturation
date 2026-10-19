import FractionalDimension.UniformCongruenceWords
import FractionalDimension.ConcreteSeedAvailability
import FractionalDimension.IntegralCarrierCover

/-! Actual uniform integral words supply the existing honest left/right Cayley
interface. The ambient gap is used only through the proved word-family theorem.
Every occurrence is retained; no injectivity or commutativity is assumed. -/
noncomputable section
open scoped BigOperators
namespace FractionalDimension.AmbientGapSpectralAvailability
open GKDistance CongruenceExpanders CayleySideTransport
open UniformCongruenceWords ConcreteSeedAvailability CanonicalCongruenceQuotient

/-- Inversion conjugates the actual unnormalized left and right operators.
The occurrence inverse permutation is essential in a nonabelian group. -/
theorem rightAdj_inversion {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (a : I → G) (p : I ≃ I) (hp : ∀ i, a (p i) = (a i)⁻¹) (f : G → ℝ) :
    rightAdj a f = invert (leftAdj a (invert f)) := by
  funext g
  simp only [rightAdj, leftAdj, invert, mul_inv_rev, inv_inv]
  calc
    (∑ i, f (g * a i)) = ∑ i, f (g * a (p i)) :=
      (Equiv.sum_comp p (fun i => f (g * a i))).symm
    _ = ∑ i, f (g * (a i)⁻¹) := by simp_rw [hp]

/-- The same L2 spectral constant applies to the right operator, with all
occurrence labels kept and no replacement of the original group law. -/
theorem right_spectral_of_left {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (a : I → G) (p : I ≃ I) (hp : ∀ i, a (p i) = (a i)⁻¹) (lam : ℝ)
    (h : SpectralBound (leftAdj a) lam) : SpectralBound (rightAdj a) lam := by
  refine ⟨h.1, ?_⟩
  intro f hf
  have hc := h.2 (invert f) ((sum_invert f).trans hf)
  rw [energy_invert] at hc
  rw [rightAdj_inversion a p hp f, energy_invert]
  exact hc

/-- Exact passage from normalized exponent -1/2+epsilon to unnormalized
exponent 1/2+epsilon, using the proved positive occurrence count. -/
theorem normalization_exponent (D : ℕ) (hD : 0 < D) (epsilon : ℝ) :
    (D : ℝ) * (2 * (D : ℝ)^(-1/2+epsilon)) =
      2 * (D : ℝ)^(1/2+epsilon) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hexp : (D : ℝ)^(1/2+epsilon) = (D : ℝ)*(D : ℝ)^(-1/2+epsilon) := by
    calc
      _ = (D : ℝ)^(1+(-1/2+epsilon)) := by congr 1; ring
      _ = (D : ℝ)*(D : ℝ)^(-1/2+epsilon) := by
        rw [Real.rpow_add hd, Real.rpow_one]
  rw [hexp]
  ring

/-- Quotient images of the one fixed integral occurrence list. -/
def quotientLabels {J : Type*} {a : J → TowerSchreier.ZSL} {epsilon L : ℝ}
    (F : Family a epsilon L) (u : ℕ) : Fin (1024*F.d) → GammaQuotient u :=
  fun i => QuotientGroup.mk (F.labels i)

theorem quotient_inverse {J : Type*} {a : J → TowerSchreier.ZSL} {epsilon L : ℝ}
    (F : Family a epsilon L) (u : ℕ) (i : Fin (1024*F.d)) :
    quotientLabels F u (F.inverse i) = (quotientLabels F u i)⁻¹ := by
  simpa only [quotientLabels, QuotientGroup.mk_inv] using congrArg
    (fun x : CongruenceTower.GammaThree => (QuotientGroup.mk x : GammaQuotient u))
    (F.inverse_labels i)

theorem quotient_coherent {J : Type*} {a : J → TowerSchreier.ZSL} {epsilon L : ℝ}
    (F : Family a epsilon L) {u v : ℕ} (hvu : v ≤ u) (i : Fin (1024*F.d)) :
    quotientReduce hvu (quotientLabels F u i) = quotientLabels F v i :=
  F.coherent hvu i

/-- The desired Cayley record is an OUTPUT derived from the actual word family.
Both label lists are the same quotient images of the integral list, and their
one inverse permutation and spectral constant precede every depth. -/
theorem family_cayley_inputs {J : Type*} {a : J → TowerSchreier.ZSL} {epsilon L : ℝ}
    (F : Family a epsilon L) (u : ℕ) :
    CayleyExpansionInputs (quotientLabels F u) (quotientLabels F u)
      F.inverse F.inverse (1024*F.d)
      (2*((1024*F.d : ℕ):ℝ)^(1/2+epsilon))
      (2*((1024*F.d : ℕ):ℝ)^(1/2+epsilon)) := by
  have hD : 0 < 1024*F.d := Nat.mul_pos (by decide) F.positive
  letI : Nonempty (Fin (1024*F.d)) := ⟨⟨0,hD⟩⟩
  have hnorm : SpectralBound (normalizedAdj (quotientLabels F u))
      (2*((1024*F.d : ℕ):ℝ)^(-1/2+epsilon)) := F.spectral u
  have hleft := (normalized_iff (quotientLabels F u) _).mp hnorm
  rw [Fintype.card_fin, normalization_exponent _ hD epsilon] at hleft
  exact {
    cardA := Fintype.card_fin _
    cardB := Fintype.card_fin _
    inverseA := quotient_inverse F u
    inverseB := quotient_inverse F u
    involutionA := F.inverse_involutive
    involutionB := F.inverse_involutive
    spectralA := hleft
    spectralB := right_spectral_of_left _ F.inverse (quotient_inverse F u) _ hleft }

/-- Actual all-depth spectral availability, obtained without a Cayley premise. -/
theorem family_spectral_availability {J : Type*} {a : J → TowerSchreier.ZSL}
    {epsilon L : ℝ} (F : Family a epsilon L) :
    SpectralFamilyAvailability (fun u => GammaQuotient u) epsilon (1024*F.d) := by
  exact ⟨quotientLabels F, quotientLabels F, F.inverse, F.inverse,
    2*((1024*F.d : ℕ):ℝ)^(1/2+epsilon),
    2*((1024*F.d : ℕ):ℝ)^(1/2+epsilon),
    family_cayley_inputs F, le_rfl, le_rfl⟩

/-- A genuine uniform ambient Poincare gap implies cofinal almost-Ramanujan
availability on the original integer-congruence quotient tower. -/
theorem cofinal_spectral_of_uniform_ambient {J : Type*} [Fintype J] [Nonempty J]
    (a : J → TowerSchreier.ZSL) (invJ : J → J)
    (hi : Function.Involutive invJ) (ha : ∀ j, a (invJ j) = (a j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare (fun j => CongruenceTower.integerReduction u (a j)) g)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∀ N : ℕ, ∃ D : ℕ, N ≤ D ∧
      SpectralFamilyAvailability (fun u => GammaQuotient u) epsilon D := by
  intro N
  obtain ⟨F⟩ := exists_uniform_family a invJ hi ha g hg ambient epsilon he (N : ℝ)
  refine ⟨1024*F.d, ?_, family_spectral_availability F⟩
  exact_mod_cast F.large

end FractionalDimension.AmbientGapSpectralAvailability