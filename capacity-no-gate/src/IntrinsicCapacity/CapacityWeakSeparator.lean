import FractionalDimension.AssouadSeparatorProof
import FractionalDimension.BGKLDistance
import IntrinsicCapacity.CapacityMetric

/-!
# Hereditary separators and no-gate distance from weak graph geometry

The polynomial volume exponent enters only in the block size estimates.
The bound on how many net centers can affect a vertex enters only in the cut cost.
No connectedness, lower volume estimate, or upper sphere estimate is required.
-/

namespace FractionalDimension.CapacityWeakSeparator

open scoped BigOperators
open CapacityMetric

/-- A uniform decomposition after deleting a small cut at each integer radius. -/
def ClusterCutData (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) (beta Cb K : ℝ) : Prop :=
  ∀ m (U : Finset (Fin (n m))) (R : ℕ), 1 ≤ R →
    ∃ (cut Z : Finset (Fin (n m))) (blocks : Fin (n m) → Finset (Fin (n m))),
      cut ⊆ U ∧ Z.biUnion blocks = U \ cut ∧
      (Z : Set (Fin (n m))).Pairwise (fun z w => Disjoint (blocks z) (blocks w)) ∧
      (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w →
        ∀ v ∈ blocks z, ∀ x ∈ blocks w, ¬ (G m).Adj v x) ∧
      (∀ z ∈ Z, ((blocks z).card : ℝ) ≤ Cb * (2 * (R : ℝ)) ^ beta) ∧
      (R : ℝ) * (cut.card : ℝ) ≤ K * (U.card : ℝ)

/-- Balance the survivor blocks at a scale set by their polynomial volume. -/
theorem hereditarySeparators_of_clusterCutData {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {beta Cb K : ℝ}
    (hbeta : 1 < beta) (hCb : 0 < Cb) (hK : 0 < K)
    (hcuts : ClusterCutData n G beta Cb K) :
    HereditarySeparators n G (1 - 1 / beta) := by
  classical
  obtain ⟨B, hB, hscale⟩ := separator_scale_exists beta Cb K hbeta hCb hK
  refine ⟨B, hB, ?_⟩
  intro m U
  rcases hscale U.card with hsmall | ⟨R, hR, hmass, hbudget⟩
  · exact ⟨AssouadSeparatorProof.allCutSeparator (G m) U, hsmall⟩
  · obtain ⟨cut, Z, blocks, hcut, hcover, hdis, hno, hblocks, hcost⟩ := hcuts m U R hR
    have hsmall : ∀ z ∈ Z, 3 * (blocks z).card ≤ U.card := by
      intro z hz
      have hh : 3 * ((blocks z).card : ℝ) ≤ (U.card : ℝ) := by
        nlinarith [hblocks z hz]
      exact_mod_cast hh
    obtain ⟨S, hScut⟩ := balanced_separator_of_small_blocks
      (G m) U cut Z blocks hcut hcover hdis hno hsmall
    refine ⟨S, le_trans ?_ hbudget⟩
    rw [hScut]
    have hRpos : (0 : ℝ) < (R : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
    apply (le_div_iff₀ hRpos).2
    nlinarith [hcost]

private theorem separatorExponent_pos {beta : ℝ} (hbeta : 1 < beta) :
    0 < 1 - 1 / beta := by
  have h : 1 / beta < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one hbeta
  linarith

/-- The no-gate distance ceiling on the same actual stabilizer families. -/
theorem distance_bound_of_clusterCutData {n : ℕ → ℕ}
    {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m)) (d : ℕ → ℕ)
    (hlogical : ∀ m, (C m).HasLogical) (hd : ∀ m, (C m).DistanceAtLeast (d m))
    {beta Cb K : ℝ} (hbeta : 1 < beta) (hCb : 0 < Cb) (hK : 0 < K)
    (hcuts : ClusterCutData n (fun m => (P m).graph) beta Cb K) :
    ∃ F : ℝ, 0 < F ∧ ∀ m, (d m : ℝ) ≤ F * (n m : ℝ) ^ (1 - 1 / beta) := by
  have hbeta_pos : 0 < beta := lt_trans zero_lt_one hbeta
  have hreciprocal : 0 < 1 / beta := one_div_pos.mpr hbeta_pos
  exact bgklDistanceInput_proved n C d P (1 - 1 / beta) hlogical hd
    (separatorExponent_pos hbeta) (by linarith)
    (hereditarySeparators_of_clusterCutData hbeta hCb hK hcuts)

/-- The h=2 exponent in Theorem 1.1(2), once the common geometry gives scale cuts. -/
theorem capacity_ii_h2_of_clusterCutData {n : ℕ → ℕ}
    {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m)) (d : ℕ → ℕ)
    (hlogical : ∀ m, (C m).HasLogical) (hd : ∀ m, (C m).DistanceAtLeast (d m))
    {beta Cb K : ℝ} (hbeta : 1 < beta) (hCb : 0 < Cb) (hK : 0 < K)
    (hcuts : ClusterCutData n (fun m => (P m).graph) beta Cb K) :
    ∃ KII : ℝ, 0 < KII ∧ ∀ m, (d m : ℝ) ^ (beta / (beta - 1)) ≤ KII * (n m : ℝ) := by
  obtain ⟨F, hF, hbound⟩ :=
    distance_bound_of_clusterCutData P d hlogical hd hbeta hCb hK hcuts
  have hb0 : 0 < beta := lt_trans zero_lt_one hbeta
  have hb1 : 0 < beta - 1 := sub_pos.mpr hbeta
  have hpower : 0 < beta / (beta - 1) := div_pos hb0 hb1
  have hexponent : (1 - 1 / beta) * (beta / (beta - 1)) = 1 := by
    field_simp [ne_of_gt hb0, ne_of_gt hb1]
  refine ⟨F ^ (beta / (beta - 1)), Real.rpow_pos_of_pos hF _, ?_⟩
  intro m
  calc
    (d m : ℝ) ^ (beta / (beta - 1)) ≤
        (F * (n m : ℝ) ^ (1 - 1 / beta)) ^ (beta / (beta - 1)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hbound m) hpower.le
    _ = F ^ (beta / (beta - 1)) * (n m : ℝ) := by
      rw [Real.mul_rpow hF.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg (n m)), hexponent, Real.rpow_one]

/-- Choose one enlarged ball with a small exterior boundary, using only upper ball growth. -/
theorem ambient_ball_boundary_averaging {N : ℕ} (G : SimpleGraph (Fin N))
    (x : Fin N) (R : ℕ) (beta Cb : ℝ) (hR : 1 ≤ R)
    (hupper : ∀ y (r : ℕ), 1 ≤ r →
      ((ambientBall G y r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta) :
    ∃ U T : Finset (Fin N),
      ambientBall G x R ⊆ U ∧
      (∀ q ∈ U, ∀ r, r ∉ U → G.Adj q r → r ∈ T) ∧
      (U.card : ℝ) ≤ (Cb * (2 : ℝ) ^ beta) * (R : ℝ) ^ beta ∧
      (T.card : ℝ) ≤ (Cb * (2 : ℝ) ^ beta) * (R : ℝ) ^ (beta - 1) := by
  classical
  let radii := Finset.Ioc R (2 * R)
  let shell (s : ℕ) := ambientBall G x s \ ambientBall G x (s - 1)
  have hnonempty : radii.Nonempty := Finset.nonempty_Ioc.mpr (by omega)
  have hcard : radii.card = R := by
    dsimp [radii]
    rw [Nat.card_Ioc]
    omega
  have hdis : (radii : Set ℕ).PairwiseDisjoint shell := by
    intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hv' : v ∈ ambientBall G x s ∧ v ∉ ambientBall G x (s - 1) :=
      Finset.mem_sdiff.mp hv
    have hw' : v ∈ ambientBall G x t ∧ v ∉ ambientBall G x (t - 1) :=
      Finset.mem_sdiff.mp hw
    rcases lt_or_gt_of_ne hne with hst | hts
    · exact hw'.2 (ambientBall_mono G x (by omega) hv'.1)
    · exact hv'.2 (ambientBall_mono G x (by omega) hw'.1)
  have hsum : ∑ t ∈ radii, (shell t).card ≤ (ambientBall G x (2 * R)).card := by
    rw [← Finset.card_biUnion hdis]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hv
    exact ambientBall_mono G x (Finset.mem_Ioc.mp hs).2 (Finset.mem_sdiff.mp hvs).1
  obtain ⟨s, hs, hmin⟩ := radii.exists_min_image (fun t => (shell t).card) hnonempty
  have hsr := Finset.mem_Ioc.mp hs
  have hmass : R * (shell s).card ≤ (ambientBall G x (2 * R)).card := by
    calc
      R * (shell s).card = ∑ _t ∈ radii, (shell s).card := by simp [hcard]
      _ ≤ ∑ t ∈ radii, (shell t).card := Finset.sum_le_sum (fun t ht => hmin t ht)
      _ ≤ (ambientBall G x (2 * R)).card := hsum
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hvolume : ((ambientBall G x (2 * R)).card : ℝ) ≤
      (Cb * (2 : ℝ) ^ beta) * (R : ℝ) ^ beta := by
    calc
      ((ambientBall G x (2 * R)).card : ℝ) ≤ Cb * (2 * (R : ℝ)) ^ beta := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hupper x (2 * R) (by omega)
      _ = (Cb * (2 : ℝ) ^ beta) * (R : ℝ) ^ beta := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRpos.le]
        ring
  refine ⟨ambientBall G x (s - 1), shell s, ambientBall_mono G x (by omega), ?_, ?_, ?_⟩
  · intro q hq y hy hadj
    have hsSucc : s - 1 + 1 = s := by omega
    have hyBall : y ∈ ambientBall G x s := by
      simpa only [hsSucc] using mem_ambientBall_succ_of_adj G x hq hadj
    exact Finset.mem_sdiff.mpr ⟨hyBall, hy⟩
  · have hsub := ambientBall_mono G x (show s - 1 ≤ 2 * R by omega)
    have hmonotone : ((ambientBall G x (s - 1)).card : ℝ) ≤
        ((ambientBall G x (2 * R)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hmonotone.trans hvolume
  · have hmul : (R : ℝ) * ((shell s).card : ℝ) ≤
        ((ambientBall G x (2 * R)).card : ℝ) := by
      exact_mod_cast hmass
    have hpow : (R : ℝ) * (R : ℝ) ^ (beta - 1) = (R : ℝ) ^ beta := by
      calc
        (R : ℝ) * (R : ℝ) ^ (beta - 1) =
            (R : ℝ) ^ (1 : ℝ) * (R : ℝ) ^ (beta - 1) := by rw [Real.rpow_one]
        _ = (R : ℝ) ^ ((1 : ℝ) + (beta - 1)) := by rw [← Real.rpow_add hRpos]
        _ = (R : ℝ) ^ beta := by congr 1; ring
    apply (mul_le_mul_iff_right₀ hRpos).mp
    calc
      (R : ℝ) * ((shell s).card : ℝ) ≤
          (Cb * (2 : ℝ) ^ beta) * (R : ℝ) ^ beta := hmul.trans hvolume
      _ = (R : ℝ) * ((Cb * (2 : ℝ) ^ beta) * (R : ℝ) ^ (beta - 1)) := by
        rw [← hpow]
        ring

/-- Below a uniform boundary-scale threshold, every actual ball is correctable. -/
theorem correctable_balls_of_hereditarySeparators {n : ℕ → ℕ}
    {C : (m : ℕ) → BinaryStabilizer (n m)}
    (P : (m : ℕ) → GeneratingPresentation (C m)) (d : ℕ → ℕ)
    (hd : ∀ m, (C m).DistanceAtLeast (d m)) {beta Cb : ℝ}
    (hbeta : 1 < beta) (hCb : 0 < Cb)
    (hupper : ∀ m x (r : ℕ), 1 ≤ r →
      ((ambientBall (P m).graph x r).card : ℝ) ≤ Cb * (r : ℝ) ^ beta)
    (hseparator : HereditarySeparators n (fun m => (P m).graph) (1 - 1 / beta)) :
    ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ m (R : ℕ), 1 ≤ R → Cstar * (R : ℝ) ^ (beta - 1) < (d m : ℝ) →
        ∀ x, (C m).Correctable (ambientBall (P m).graph x R) := by
  let c : ℝ := 1 - 1 / beta
  have hc : 0 < c := separatorExponent_pos hbeta
  obtain ⟨B, hB, hsep⟩ := hseparator
  let F : ℝ := geometricCoefficient B c
  let V : ℝ := Cb * (2 : ℝ) ^ beta
  let Cstar : ℝ := F * V ^ c + V
  have hF : 0 < F := geometricCoefficient_pos hB hc
  have hV : 0 < V := mul_pos hCb (Real.rpow_pos_of_pos (by norm_num) _)
  have hstar : 0 < Cstar := add_pos (mul_pos hF (Real.rpow_pos_of_pos hV _)) hV
  refine ⟨Cstar, hstar, ?_⟩
  intro m R hR hsmall x
  obtain ⟨U, T, hsub, hbound, hU, hT⟩ :=
    ambient_ball_boundary_averaging (P m).graph x R beta Cb hR (hupper m)
  have hU' : (U.card : ℝ) ^ c ≤ (V * (R : ℝ) ^ beta) ^ c :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hU hc.le
  have hbeta_nonzero : beta ≠ 0 := ne_of_gt (lt_trans zero_lt_one hbeta)
  have hbc : beta * c = beta - 1 := by
    dsimp [c]
    field_simp [hbeta_nonzero]
  have hpow : ((R : ℝ) ^ beta) ^ c = (R : ℝ) ^ (beta - 1) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg R), hbc]
  have hbudget : (T.card : ℝ) + F * (U.card : ℝ) ^ c < (d m : ℝ) := by
    calc
      (T.card : ℝ) + F * (U.card : ℝ) ^ c ≤
          V * (R : ℝ) ^ (beta - 1) + F * (V * (R : ℝ) ^ beta) ^ c :=
        add_le_add hT (mul_le_mul_of_nonneg_left hU' hF.le)
      _ = Cstar * (R : ℝ) ^ (beta - 1) := by
        rw [Real.mul_rpow hV.le (Real.rpow_nonneg (Nat.cast_nonneg R) _), hpow]
        dsimp [Cstar]
        ring
      _ < (d m : ℝ) := hsmall
  exact (correctable_of_boundary_budget (C m) (P m) (d m) (hd m) B F c hF
    (coefficient_le_geometricCoefficient hB.le hc)
    (fun _ _ hu hv hcontract => separator_child_budget hB hc hu hv hcontract)
    (hsep m) U T hbound hbudget).mono hsub

end FractionalDimension.CapacityWeakSeparator
