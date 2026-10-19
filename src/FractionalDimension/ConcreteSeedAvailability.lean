import FractionalDimension.CayleyFamilyReindex
import FractionalDimension.RepeatedDegreeSlack
import FractionalDimension.KPConstructionRows
import FractionalDimension.GKSlackBridge

/-! Conditional fixed seed families from honest cofinal spectral availability.
Availability refers only to real Cayley operators on the supplied actual group
tower. It remains an explicit mathematical premise. Degree, local codes, basis
matrices, inverse labels and the positive distance coefficient are all selected
once before the layer index. No complete construction claim is made here. -/
namespace FractionalDimension.ConcreteSeedAvailability
open GKDistance KPConstructionRows

/-- A genuinely uniform almost-Ramanujan family at one available old degree.
Both inverse permutations and both real spectral constants precede all layers. -/
def SpectralFamilyAvailability (G : ℕ→Type) [∀ m, Group (G m)] [∀ m, Fintype (G m)]
    (epsilon : ℝ) (D : ℕ) : Prop :=
  ∃ a b : (m : ℕ)→Fin D→G m,
  ∃ p q : Fin D≃Fin D,
  ∃ la lb : ℝ,
    (∀ m, CayleyExpansionInputs (a m) (b m) p q D la lb) ∧
    la ≤ 2*(D:ℝ)^(1/2+epsilon) ∧ lb ≤ 2*(D:ℝ)^(1/2+epsilon)

/-- Honest spectral availability supplies one actual fixed matrix family with
positive ordinary distance density and quarter-rate dimension at every layer.
The local product-expanding pair is constructed, not supplied as a premise. -/
theorem exists_fixed_seed_of_spectral_availability
    (G : ℕ→Type) [∀ m, Group (G m)] [∀ m, Fintype (G m)] [∀ m, DecidableEq (G m)]
    (epsilon : ℝ) (he : 0 ≤ epsilon) (heSmall : epsilon < 1/8)
    (hunbounded : ∀ N : ℕ, ∃ D, N ≤ D ∧ SpectralFamilyAvailability G epsilon D)
    (N : ℕ) :
    ∃ D : ℕ, ∃ W : Witness D,
    ∃ a b : (m : ℕ)→Fin (1024*D)→G m,
    ∃ p q : Fin (1024*D)≃Fin (1024*D),
    ∃ c : ℝ, N ≤ D ∧ 0 < c ∧ ∀ m : ℕ,
      Fintype.card (G m)*(512*D)^2 ≤
        (TannerSeed.code (a m) (b m) p q W.rows.u W.rows.v W.rows.r W.rows.z
          W.rows.orthogonal_A W.rows.orthogonal_B).encodedQubits ∧
      (TannerSeed.code (a m) (b m) p q W.rows.u W.rows.v W.rows.r W.rows.z
          W.rows.orthogonal_A W.rows.orthogonal_B).encodedQubits ≤
        Fintype.card (G m)*(1024*D)^2 ∧
      (TannerSeed.code (a m) (b m) p q W.rows.u W.rows.v W.rows.r W.rows.z
          W.rows.orthogonal_A W.rows.orthogonal_B).DistanceAtLeast ⌈c*(Fintype.card (G m):ℝ)⌉₊ := by
  obtain ⟨D,hN,havailable,hD,hfeasible⟩ := SeedSpectralSlack.exists_available_kp_degree
    (SpectralFamilyAvailability G epsilon) hunbounded epsilon he heSmall N
  rcases havailable with ⟨a,b,p,q,la,lb,C,hla,hlb⟩
  obtain ⟨af,bf,pf,qf,CF,_,_⟩ := repeat_cayley_family_to_fin 1024 D a b p q la lb C
  obtain ⟨W⟩ := witness_nonempty D hD
  let K : ℝ := 1024*(D:ℝ)^(2*epsilon)
  let alpha : ℝ := SeedSpectralSlack.selectedAlpha (1/33554432) K
  let c : ℝ := alpha*(1/33554432:ℝ)^2/(4*(1024*D:ℕ))*((1024*D:ℕ):ℝ)^2
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0:ℝ) < D := by linarith
  have hDelta : (0:ℝ) < (1024*D:ℕ) := by exact_mod_cast (by omega : 0 < 1024*D)
  have hK0 : 1 ≤ (D:ℝ)^(2*epsilon) := Real.one_le_rpow hDr (by linarith)
  have hK : 1 ≤ K := by dsimp [K]; nlinarith
  have hla0 := slack_spectral_square (D:ℝ) epsilon la hDp (C 0).spectralA.1 hla
  have hlb0 := slack_spectral_square (D:ℝ) epsilon lb hDp (C 0).spectralB.1 hlb
  have hla' : ((1024:ℝ)*la)^2 ≤ 4*K*(1024*D:ℕ) := by
    simpa only [K, Nat.cast_ofNat] using repeated_spectral_slack 1024 D la ((D:ℝ)^(2*epsilon)) hla0
  have hlb' : ((1024:ℝ)*lb)^2 ≤ 4*K*(1024*D:ℕ) := by
    simpa only [K, Nat.cast_ofNat] using repeated_spectral_slack 1024 D lb ((D:ℝ)^(2*epsilon)) hlb0
  have hc : 0 < c := by
    have hcoef := slack_coefficient_pos (1/33554432) (1024*D:ℕ) K (by norm_num) hDelta hK
    dsimp only [c, alpha]
    exact mul_pos hcoef (pow_pos hDelta 2)
  refine ⟨D,W,af,bf,pf,qf,c,hN,hc,fun m => ?_⟩
  obtain ⟨hlo,hhi⟩ := W.seed_encodedQubits_bounds (af m) (bf m) pf qf
  refine ⟨hlo,hhi,?_⟩
  have hdist := slack_feasible_distanceAtLeast (af m) (bf m) pf qf
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
    W.CA W.CB W.rows.u_span W.rows.v_span W.rows.r_span W.rows.z_span
    (1/33554432) (1024*D) W.expansion K alpha ((1024:ℝ)*la) ((1024:ℝ)*lb)
    (CF m) hK hla' hlb' hfeasible
  have heq : alpha*(1/33554432:ℝ)^2/(4*(1024*D:ℕ))*
      ((Fintype.card (G m):ℝ)*(1024*D:ℕ)^2) = c*(Fintype.card (G m):ℝ) := by
    dsimp only [c]
    ring
  rwa [heq] at hdist
end FractionalDimension.ConcreteSeedAvailability
