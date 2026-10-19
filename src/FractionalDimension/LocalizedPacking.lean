import FractionalDimension.LocalizedBalls
import FractionalDimension.AhlforsCovering

/-!
# Localized separated-net packing

All counts below follow from the actual graph metric and the stated ball
lower/upper estimates. The overlap estimate retains exactly the factor 9^beta
and the natural ceiling used in the manuscript.
-/

namespace FractionalDimension.LocalizedBound

variable {n : ℕ}

/-- Reconcile the proved generic real-ball packing theorem with native integer balls. -/
@[simp] theorem realBall_nat_eq_ball (G : SimpleGraph (Fin n)) (q : Fin n) (t : ℕ) :
    AhlforsCovering.realBall G q (t : ℝ) = ball G q t := by
  classical
  ext v
  simp only [AhlforsCovering.mem_realBall, mem_ball, Nat.cast_le]

/-- A maximal strict R-separated finite net covers every physical vertex. -/
theorem exists_separated_cover (G : SimpleGraph (Fin n)) (R : ℕ) :
    ∃ Z : Finset (Fin n), AssouadSeparatorProof.Separated G Z R ∧
      ∀ v, ∃ z ∈ Z, G.dist z v ≤ R := by
  obtain ⟨Z, _, hsep, hcover⟩ :=
    AssouadSeparatorProof.exists_separated_net G Finset.univ R
  exact ⟨Z, hsep, fun v => hcover v (Finset.mem_univ v)⟩

/-- The half-radius has the exact elementary scale bounds used in packing. -/
theorem half_radius_bounds (R : ℕ) (hR : 6 ≤ R) :
    1 ≤ R / 2 ∧ 2 * (R / 2) ≤ R ∧
      (R : ℝ) / 3 ≤ (R / 2 : ℕ) ∧ 2 * R + 1 + R / 2 ≤ 3 * R := by
  have hthird : R ≤ 3 * (R / 2) := by omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  have hthirdReal : (R : ℝ) ≤ 3 * (R / 2 : ℕ) := by exact_mod_cast hthird
  linarith

/-- Closed half-radius balls at strictly R-separated centers are disjoint. -/
theorem separated_half_balls_disjoint (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (Z : Finset (Fin n)) (R : ℕ)
    (hsep : AssouadSeparatorProof.Separated G Z R) :
    (Z : Set (Fin n)).PairwiseDisjoint (fun z => ball G z (R / 2)) := by
  classical
  intro z hz w hw hne
  apply Finset.disjoint_left.mpr
  intro x hzx hwx
  have h1 := (mem_ball G z x (R / 2)).mp hzx
  have h2 := (mem_ball G w x (R / 2)).mp hwx
  have htri : G.dist z w ≤ G.dist z x + G.dist w x := by
    simpa only [SimpleGraph.dist_comm] using
      (hconn.dist_triangle (u := z) (v := x) (w := w))
  have hs := hsep z hz w hw hne
  omega


/-- Packing the disjoint half-balls gives the printed total-center estimate. -/
theorem separated_centers_card_bound
    (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (R : ℕ) (hR : 6 ≤ R) (beta cb : ℝ)
    (hbeta : 0 ≤ beta) (hcb : 0 < cb)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6 * R →
      cb * (t : ℝ) ^ beta ≤ ((ball G q t).card : ℝ))
    (Z : Finset (Fin n)) (hsep : AssouadSeparatorProof.Separated G Z R) :
    (Z.card : ℝ) ≤ (3 : ℝ) ^ beta * n / (cb * (R : ℝ) ^ beta) := by
  classical
  let a := R / 2
  obtain ⟨ha1, _, haThird, _⟩ := half_radius_bounds R hR
  have haPos : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hRPos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hdis : (Z : Set (Fin n)).PairwiseDisjoint (fun z => ball G z a) :=
    separated_half_balls_disjoint G hconn Z R hsep
  have hcount : ∑ z ∈ Z, (ball G z a).card ≤ n := by
    rw [← Finset.card_biUnion hdis]
    have h := Finset.card_le_card
      (Finset.subset_univ (Z.biUnion (fun z => ball G z a)))
    simpa using h
  have hcountReal : (∑ z ∈ Z, ((ball G z a).card : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast hcount
  have hlow : (Z.card : ℝ) * (cb * (a : ℝ) ^ beta) ≤
      ∑ z ∈ Z, ((ball G z a).card : ℝ) := by
    calc
      _ = ∑ _z ∈ Z, cb * (a : ℝ) ^ beta := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z _ => hlower z a ha1 (by dsimp [a]; omega))
  have haPow : 0 < (a : ℝ) ^ beta := Real.rpow_pos_of_pos haPos beta
  have hRPow : 0 < (R : ℝ) ^ beta := Real.rpow_pos_of_pos hRPos beta
  have hquot : (Z.card : ℝ) ≤ (n : ℝ) / (cb * (a : ℝ) ^ beta) :=
    (le_div_iff₀ (mul_pos hcb haPow)).mpr (hlow.trans hcountReal)
  have hratio : (R : ℝ) / (a : ℝ) ≤ 3 := by
    apply (div_le_iff₀ haPos).mpr
    change (R : ℝ) / 3 ≤ (a : ℝ) at haThird
    linarith
  have hp : ((R : ℝ) / (a : ℝ)) ^ beta ≤ (3 : ℝ) ^ beta :=
    Real.rpow_le_rpow (by positivity) hratio hbeta
  calc
    _ ≤ (n : ℝ) / (cb * (a : ℝ) ^ beta) := hquot
    _ = (((R : ℝ) / (a : ℝ)) ^ beta * n) / (cb * (R : ℝ) ^ beta) := by
      rw [Real.div_rpow hRPos.le haPos.le]
      field_simp
    _ ≤ (3 : ℝ) ^ beta * n / (cb * (R : ℝ) ^ beta) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)) (mul_pos hcb hRPow).le

/-- Native integer version of the existing proved packing-count lemma. -/
theorem packing_count_nat (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (v : Fin n) (T a : ℕ) (Z : Finset (Fin n))
    (hZ : Z ⊆ ball G v T)
    (hsep : AssouadSeparatorProof.Separated G Z (2 * a)) :
    ∑ z ∈ Z, (ball G z a).card ≤ (ball G v (T + a)).card := by
  have hZreal : Z ⊆ AhlforsCovering.realBall G v (T : ℝ) := by
    simpa only [realBall_nat_eq_ball] using hZ
  have h := AhlforsCovering.packing_count hconn v (T : ℝ) a Z hZreal hsep
  simpa only [← Nat.cast_add, realBall_nat_eq_ball] using h

/-- The centers relevant to one vertex in the localized random-radius argument. -/
noncomputable def relevantCenters (G : SimpleGraph (Fin n))
    (Z : Finset (Fin n)) (R : ℕ) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Z.filter (fun z => G.dist v z ≤ 2 * R + 1)

/-- Local Ahlfors ball counts force the exact uniform center-overlap bound.
Only radii up to 3R are used, all inside the manuscript's 6R premise. -/
theorem relevantCenters_card_bound
    (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (R : ℕ) (hR : 6 ≤ R) (beta cb Cb : ℝ)
    (hbeta : 0 ≤ beta) (hcb : 0 < cb) (hCb : 0 < Cb)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6 * R →
      cb * (t : ℝ) ^ beta ≤ ((ball G q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6 * R →
      ((ball G q t).card : ℝ) ≤ Cb * (t : ℝ) ^ beta)
    (Z : Finset (Fin n)) (hsep : AssouadSeparatorProof.Separated G Z R)
    (v : Fin n) :
    (relevantCenters G Z R v).card ≤ ⌈(Cb / cb) * (9 : ℝ) ^ beta⌉₊ := by
  classical
  let a := R / 2
  let W := relevantCenters G Z R v
  obtain ⟨ha1, h2a, haThird, hrad⟩ := half_radius_bounds R hR
  have haPos : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hW : W ⊆ ball G v (2 * R + 1) := by
    intro z hz
    exact (mem_ball G v z (2 * R + 1)).mpr (Finset.mem_filter.mp hz).2
  have hsepW : AssouadSeparatorProof.Separated G W (2 * a) := by
    intro z hz w hw hne
    have h := hsep z (Finset.mem_filter.mp hz).1 w
      (Finset.mem_filter.mp hw).1 hne
    omega
  have hcount := packing_count_nat G hconn v (2 * R + 1) a W hW hsepW
  have hcountReal : (∑ z ∈ W, ((ball G z a).card : ℝ)) ≤
      ((ball G v (2 * R + 1 + a)).card : ℝ) := by exact_mod_cast hcount
  have hlow : (W.card : ℝ) * (cb * (a : ℝ) ^ beta) ≤
      ∑ z ∈ W, ((ball G z a).card : ℝ) := by
    calc
      _ = ∑ _z ∈ W, cb * (a : ℝ) ^ beta := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z _ => hlower z a ha1 (by dsimp [a]; omega))
  have hsub : ball G v (2 * R + 1 + a) ⊆ ball G v (3 * R) :=
    ball_mono G v hrad
  have hcards : ((ball G v (2 * R + 1 + a)).card : ℝ) ≤
      ((ball G v (3 * R)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hprod : (W.card : ℝ) * (cb * (a : ℝ) ^ beta) ≤
      Cb * ((3 * R : ℕ) : ℝ) ^ beta :=
    hlow.trans (hcountReal.trans (hcards.trans (hupper v (3 * R) (by omega) (by omega))))
  have hpowPos : 0 < (a : ℝ) ^ beta := Real.rpow_pos_of_pos haPos beta
  have hbound : (W.card : ℝ) ≤ (Cb / cb) * ((3 * (R : ℝ)) / (a : ℝ)) ^ beta := by
    have hdiv := (le_div_iff₀ (mul_pos hcb hpowPos)).mpr hprod
    calc
      _ ≤ Cb * ((3 * R : ℕ) : ℝ) ^ beta / (cb * (a : ℝ) ^ beta) := hdiv
      _ = (Cb / cb) * ((3 * (R : ℝ)) / (a : ℝ)) ^ beta := by
        rw [Real.div_rpow (by positivity) haPos.le]
        push_cast
        field_simp
  have hratio : (3 * (R : ℝ)) / (a : ℝ) ≤ 9 := by
    apply (div_le_iff₀ haPos).mpr
    change (R : ℝ) / 3 ≤ (a : ℝ) at haThird
    linarith
  have hpow : ((3 * (R : ℝ)) / (a : ℝ)) ^ beta ≤ (9 : ℝ) ^ beta :=
    Real.rpow_le_rpow (by positivity) hratio hbeta
  have hreal : (W.card : ℝ) ≤ (Cb / cb) * (9 : ℝ) ^ beta :=
    hbound.trans (mul_le_mul_of_nonneg_left hpow (div_pos hCb hcb).le)
  have hceil := Nat.le_ceil ((Cb / cb) * (9 : ℝ) ^ beta)
  change W.card ≤ _
  exact_mod_cast hreal.trans hceil

end FractionalDimension.LocalizedBound
