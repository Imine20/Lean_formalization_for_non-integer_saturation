import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Almost-Ramanujan spectral slack for the actual seed-distance proof

The narrower conditional proof assumed lambda^2<=4*Delta. With a fixed
additional factor K>=1, its raw counting budgets remain feasible after
choosing alpha=rho^2/(1024*K). These are scalar consequences, not an
expander/local-code existence theorem or a seed distance assumption.
-/

namespace FractionalDimension.SeedSpectralSlack
open Filter

/-- The genuine numerical conditions used by the generalized counting budget. -/
def Feasible (rho Delta K alpha : ℝ) : Prop :=
  0 < alpha ∧ alpha ≤ 1/2 ∧ alpha ≤ rho/2 ∧
    1024*alpha*K ≤ rho^2 ∧ 4096*K^2 ≤ alpha^2*rho^2*Delta

noncomputable def selectedAlpha (rho K : ℝ) : ℝ := rho^2/(1024*K)

theorem feasible_of_degree_slack (rho Delta K : ℝ)
    (hr : 0 < rho) (hr1 : rho ≤ 1) (hK : 1 ≤ K)
    (hdegree : (2:ℝ)^32*K^4 ≤ rho^6*Delta) :
    Feasible rho Delta K (selectedAlpha rho K) := by
  have hKpos : 0 < K := by linarith
  have ha : 0 < selectedAlpha rho K := by unfold selectedAlpha; positivity
  have hr2 : rho^2 ≤ rho := by nlinarith
  have hAlphaUpper : selectedAlpha rho K ≤ rho^2/1024 := by
    unfold selectedAlpha
    exact div_le_div_of_nonneg_left (sq_nonneg rho) (by norm_num) (by nlinarith)
  refine ⟨ha, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have heq : 1024*selectedAlpha rho K*K = rho^2 := by
      unfold selectedAlpha
      field_simp

    exact heq.le
  · apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 1024^2*K^2 by positivity)).mp
    calc
      (4096*K^2)*(1024^2*K^2) = (2:ℝ)^32*K^4 := by ring
      _ ≤ rho^6*Delta := hdegree
      _ = (selectedAlpha rho K)^2*rho^2*Delta*(1024^2*K^2) := by
        unfold selectedAlpha
        field_simp
  

/-- The required degree slack has a positive exponent for epsilon<1/8. -/
theorem degree_slack_of_power (rho Delta epsilon : ℝ)
    (hr : 0 < rho) (hD : 0 < Delta)
    (hpower : (2:ℝ)^32/rho^6 ≤ Delta^(1-8*epsilon)) :
    (2:ℝ)^32*(Delta^(2*epsilon))^4 ≤ rho^6*Delta := by
  have hfour : (Delta^(2*epsilon))^4 = Delta^(8*epsilon) := by
    rw [← Real.rpow_mul_natCast hD.le]
    congr 1
    ring
  have hp : (2:ℝ)^32 ≤ rho^6*Delta^(1-8*epsilon) := by
    have hh := (div_le_iff₀ (show (0:ℝ) < rho^6 by positivity)).mp hpower
    simpa only [mul_comm] using hh
  rw [hfour]
  calc
    (2:ℝ)^32*Delta^(8*epsilon) ≤
      (rho^6*Delta^(1-8*epsilon))*Delta^(8*epsilon) :=
        mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hD.le _)
    _ = rho^6*Delta := by
      rw [mul_assoc, ← Real.rpow_add hD]
      rw [show (1-8*epsilon)+(8*epsilon) = (1:ℝ) by ring, Real.rpow_one]

/-- Every sufficiently large integer degree meets the honest slack conditions. -/
theorem eventually_feasible_degrees (rho epsilon : ℝ)
    (hr : 0 < rho) (hr1 : rho ≤ 1)
    (heps : 0 ≤ epsilon) (hepsSmall : epsilon < 1/8) :
    ∀ᶠ Delta : ℕ in atTop,
      1 ≤ Delta ∧ Feasible rho (Delta:ℝ) ((Delta:ℝ)^(2*epsilon))
        (selectedAlpha rho ((Delta:ℝ)^(2*epsilon))) := by
  have hp : 0 < 1-8*epsilon := by linarith
  have ht : Tendsto (fun Delta : ℕ => (Delta:ℝ)^(1-8*epsilon)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ht.eventually (eventually_ge_atTop ((2:ℝ)^32/rho^6))] with Delta hD hpow
  have hDreal : (1:ℝ) ≤ Delta := by exact_mod_cast hD
  have hK : 1 ≤ (Delta:ℝ)^(2*epsilon) :=
    Real.one_le_rpow hDreal (by linarith)
  exact ⟨hD, feasible_of_degree_slack rho Delta _ hr hr1 hK
    (degree_slack_of_power rho Delta epsilon hr (by linarith) hpow)⟩

/-- Unbounded AVAILABLE degrees suffice; arbitrary integers are not postulated
available. The selected degree and alpha are fixed before varying code layers. -/
theorem exists_available_degree_with_slack (available : ℕ → Prop)
    (hunbounded : ∀ N : ℕ, ∃ Delta, N ≤ Delta ∧ available Delta)
    (rho epsilon : ℝ) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (heps : 0 ≤ epsilon) (hepsSmall : epsilon < 1/8) (N : ℕ) :
    ∃ Delta : ℕ, N ≤ Delta ∧ available Delta ∧ 1 ≤ Delta ∧
      Feasible rho (Delta:ℝ) ((Delta:ℝ)^(2*epsilon))
        (selectedAlpha rho ((Delta:ℝ)^(2*epsilon))) := by
  obtain ⟨D0,hD0⟩ := eventually_atTop.mp
    (eventually_feasible_degrees rho epsilon hr hr1 heps hepsSmall)
  obtain ⟨Delta,hDelta,havailable⟩ := hunbounded (max N D0)
  rcases hD0 Delta ((le_max_right N D0).trans hDelta) with ⟨hD,hfeasible⟩
  exact ⟨Delta,(le_max_left N D0).trans hDelta,havailable,hD,hfeasible⟩

/-- Honest clustering coefficient with an additional squared-spectral factor K. -/
theorem clustering_coefficient (rho Delta K l A : ℝ)
    (hr : 0 < rho) (hd : 0 < Delta) (hA : 0 ≤ A)
    (hl : l^2 ≤ 4*K*Delta) :
    4*l^2*A/(rho*Delta/2)^2 ≤ 64*K/(rho^2*Delta)*A := by
  calc
    _ ≤ 4*(4*K*Delta)*A/(rho*Delta/2)^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) hA)
        (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- Honest diagonal density coefficient; both occurrence spectral bounds enter. -/
theorem density_coefficient (rho Delta K alpha la lb A : ℝ)
    (hr : 0 < rho) (hd : 0 < Delta) (hK : 0 ≤ K) (ha : 0 < alpha) (hA : 0 ≤ A)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta) :
    4*(la*lb)^2*A/(alpha*rho*Delta^2)^2 ≤
      64*K^2/(alpha^2*rho^2*Delta^2)*A := by
  have hp : (la*lb)^2 ≤ 16*K^2*Delta^2 := by
    have hh := mul_le_mul hla hlb (sq_nonneg lb) (by positivity : 0 ≤ 4*K*Delta)
    nlinarith
  calc
    _ ≤ 4*(16*K^2*Delta^2)*A/(alpha*rho*Delta^2)^2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hA)
        (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- The SAME5/64 counting budget holds with the genuinely weaker spectral bounds. -/
theorem budget_coefficient (rho Delta K alpha l la lb A B S : ℝ)
    (hr : 0 < rho) (hd : 0 < Delta) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAS : A ≤ S) (hBS : B ≤ S)
    (hl : l^2 ≤ 4*K*Delta) (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (hf : Feasible rho Delta K alpha) :
    alpha*Delta*(4*l^2*A/(rho*Delta/2)^2) +
      Delta*(4*(la*lb)^2*B/(alpha*rho*Delta^2)^2) ≤ 5/64*S := by
  rcases hf with ⟨ha,_,_,hsmall,hdegree⟩
  have hc := clustering_coefficient rho Delta K l A hr hd hA hl
  have he := density_coefficient rho Delta K alpha la lb B hr hd hK ha hB hla hlb
  have hc' : alpha*Delta*(64*K/(rho^2*Delta)*A) ≤ S/16 := by
    have hid : alpha*Delta*(64*K/(rho^2*Delta)*A) = 64*alpha*K/rho^2*A := by
      field_simp

    rw [hid]
    have hh : 64*alpha*K/rho^2 ≤ 1/16 := by
      apply (div_le_iff₀ (show (0:ℝ) < rho^2 by positivity)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_right hh hA).trans (by linarith)
  have he' : Delta*(64*K^2/(alpha^2*rho^2*Delta^2)*B) ≤ S/64 := by
    have hid : Delta*(64*K^2/(alpha^2*rho^2*Delta^2)*B) =
        64*K^2/(alpha^2*rho^2*Delta)*B := by field_simp
    rw [hid]
    have hh : 64*K^2/(alpha^2*rho^2*Delta) ≤ 1/64 := by
      apply (div_le_iff₀ (show (0:ℝ) < alpha^2*rho^2*Delta by positivity)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_right hh hB).trans (by linarith)
  have hc'' := mul_le_mul_of_nonneg_left hc (show 0 ≤ alpha*Delta by positivity)
  have he'' := mul_le_mul_of_nonneg_left he hd.le
  linarith

/-- The separate exceptional-set cost uses the same weakened spectral inputs. -/
theorem exceptional_coefficient (rho Delta K alpha la lb A S : ℝ)
    (hr : 0 < rho) (hd : 1 ≤ Delta) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hAS : A ≤ S)
    (hla : la^2 ≤ 4*K*Delta) (hlb : lb^2 ≤ 4*K*Delta)
    (hf : Feasible rho Delta K alpha) :
    4*(la*lb)^2*A/(alpha*rho*Delta^2)^2 ≤ S/64 := by
  rcases hf with ⟨ha,_,_,_,hdegree⟩
  have hdpos : 0 < Delta := by linarith
  have he := density_coefficient rho Delta K alpha la lb A hr hdpos hK ha hA hla hlb
  have hh : 64*K^2/(alpha^2*rho^2*Delta^2) ≤ 1/64 := by
    apply (div_le_iff₀ (show (0:ℝ) < alpha^2*rho^2*Delta^2 by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ alpha^2*rho^2*Delta by positivity)
    nlinarith
  exact he.trans ((mul_le_mul_of_nonneg_right hh hA).trans (by linarith))

end FractionalDimension.SeedSpectralSlack

#print axioms FractionalDimension.SeedSpectralSlack.feasible_of_degree_slack
#print axioms FractionalDimension.SeedSpectralSlack.degree_slack_of_power
#print axioms FractionalDimension.SeedSpectralSlack.eventually_feasible_degrees
#print axioms FractionalDimension.SeedSpectralSlack.exists_available_degree_with_slack
#print axioms FractionalDimension.SeedSpectralSlack.budget_coefficient

#print axioms FractionalDimension.SeedSpectralSlack.exceptional_coefficient
