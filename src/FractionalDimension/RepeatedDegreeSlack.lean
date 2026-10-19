import FractionalDimension.CayleyReplication
import FractionalDimension.GKSlackScalar

/-! Honest scalar selection after exact occurrence repetition. A single fixed
available old degree is selected before any code layers, with local length
exactly1024 times that degree. No intersection of unbounded sets is assumed. -/
namespace FractionalDimension.SeedSpectralSlack
open Filter Real

theorem repeated_degree_slack (q D : ℕ) (rho K : ℝ)
    (h : (2:ℝ)^32 * (q:ℝ)^3 * K^4 ≤ rho^6 * D) :
    (2:ℝ)^32 * ((q:ℝ)*K)^4 ≤ rho^6 * (q*D : ℕ) := by
  calc
    _ = (q:ℝ)*((2:ℝ)^32*(q:ℝ)^3*K^4) := by ring
    _ ≤ (q:ℝ)*(rho^6*D) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)
    _ = rho^6*(q*D : ℕ) := by push_cast; ring

theorem repeated_degree_slack_of_power (q D : ℕ) (rho epsilon : ℝ)
    (hr : 0 < rho) (hD : 0 < D)
    (hp : (2:ℝ)^32*(q:ℝ)^3/rho^6 ≤ (D:ℝ)^(1-8*epsilon)) :
    (2:ℝ)^32 * ((q:ℝ)*(D:ℝ)^(2*epsilon))^4 ≤ rho^6*(q*D : ℕ) := by
  apply repeated_degree_slack
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hfour : ((D:ℝ)^(2*epsilon))^4 = (D:ℝ)^(8*epsilon) := by
    rw [← Real.rpow_mul_natCast hDr.le]
    congr 1
    ring
  have hc : (2:ℝ)^32*(q:ℝ)^3 ≤ rho^6*(D:ℝ)^(1-8*epsilon) := by
    have hh := (div_le_iff₀ (show (0:ℝ) < rho^6 by positivity)).mp hp
    simpa only [mul_comm] using hh
  rw [hfour]
  calc
    _ ≤ (rho^6*(D:ℝ)^(1-8*epsilon))*(D:ℝ)^(8*epsilon) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hDr.le _)
    _ = rho^6*D := by
      rw [mul_assoc, ← Real.rpow_add hDr]
      rw [show (1-8*epsilon)+(8*epsilon)=(1:ℝ) by ring, Real.rpow_one]

theorem eventually_repeated_feasible (q : ℕ) (hq : 1 ≤ q)
    (rho epsilon : ℝ) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (he : 0 ≤ epsilon) (heSmall : epsilon < 1/8) :
    ∀ᶠ D : ℕ in atTop, 1 ≤ D ∧
      Feasible rho (q*D : ℕ) ((q:ℝ)*(D:ℝ)^(2*epsilon))
        (selectedAlpha rho ((q:ℝ)*(D:ℝ)^(2*epsilon))) := by
  have hpow : 0 < 1-8*epsilon := by linarith
  have ht : Tendsto (fun D : ℕ => (D:ℝ)^(1-8*epsilon)) atTop atTop :=
    (tendsto_rpow_atTop hpow).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ht.eventually (eventually_ge_atTop ((2:ℝ)^32*(q:ℝ)^3/rho^6))] with D hD hp
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hK0 : 1 ≤ (D:ℝ)^(2*epsilon) := Real.one_le_rpow hDr (by linarith)
  have hK : 1 ≤ (q:ℝ)*(D:ℝ)^(2*epsilon) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqr) (sub_nonneg.mpr hK0)]
  exact ⟨hD, feasible_of_degree_slack rho (q*D : ℕ) _ hr hr1 hK
    (repeated_degree_slack_of_power q D rho epsilon hr (by omega) hp)⟩

theorem exists_available_repeated_degree (available : ℕ → Prop)
    (hunbounded : ∀ N : ℕ, ∃ D, N ≤ D ∧ available D)
    (q : ℕ) (hq : 1 ≤ q) (rho epsilon : ℝ)
    (hr : 0 < rho) (hr1 : rho ≤ 1) (he : 0 ≤ epsilon) (heSmall : epsilon < 1/8)
    (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ available D ∧ 1 ≤ D ∧
      Feasible rho (q*D : ℕ) ((q:ℝ)*(D:ℝ)^(2*epsilon))
        (selectedAlpha rho ((q:ℝ)*(D:ℝ)^(2*epsilon))) := by
  obtain ⟨D0,hD0⟩ := eventually_atTop.mp
    (eventually_repeated_feasible q hq rho epsilon hr hr1 he heSmall)
  obtain ⟨D,hD,hA⟩ := hunbounded (max N D0)
  obtain ⟨hp,hf⟩ := hD0 D ((le_max_right N D0).trans hD)
  exact ⟨D,(le_max_left N D0).trans hD,hA,hp,hf⟩

/-- The actual KP length sequence and available spectral degrees are compatible
by exact repetition, with the fixed already-proved KP expansion constant. -/
theorem exists_available_kp_degree (available : ℕ → Prop)
    (hunbounded : ∀ N : ℕ, ∃ D, N ≤ D ∧ available D)
    (epsilon : ℝ) (he : 0 ≤ epsilon) (heSmall : epsilon < 1/8) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ available D ∧ 1 ≤ D ∧
      Feasible (1/33554432) (1024*D : ℕ) (1024*(D:ℝ)^(2*epsilon))
        (selectedAlpha (1/33554432) (1024*(D:ℝ)^(2*epsilon))) := by
  simpa only [Nat.cast_ofNat] using
    exists_available_repeated_degree available hunbounded 1024 (by decide)
      (1/33554432) epsilon (by norm_num) (by norm_num) he heSmall N

end FractionalDimension.SeedSpectralSlack
