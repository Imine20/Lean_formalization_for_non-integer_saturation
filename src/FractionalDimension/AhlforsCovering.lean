import FractionalDimension.AssouadSeparatorProof

open scoped BigOperators
namespace FractionalDimension.AhlforsCovering

noncomputable def realBall {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) (r : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun w => (G.dist v w : ℝ) ≤ r)

@[simp] theorem mem_realBall {N : ℕ} (G : SimpleGraph (Fin N))
    (v w : Fin N) (r : ℝ) : w ∈ realBall G v r ↔ (G.dist v w : ℝ) ≤ r := by
  classical
  simp [realBall]

/-- Disjoint metric balls give the genuine counting inequality for a separated net. -/
theorem packing_count {N : ℕ} {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) (v : Fin N) (R : ℝ) (q : ℕ)
    (Z : Finset (Fin N)) (hZ : Z ⊆ realBall G v R)
    (hsep : AssouadSeparatorProof.Separated G Z (2*q)) :
    ∑ z ∈ Z, (realBall G z (q : ℝ)).card ≤
      (realBall G v (R+(q : ℝ))).card := by
  classical
  have hdis : (Z : Set (Fin N)).PairwiseDisjoint (fun z => realBall G z (q : ℝ)) := by
    intro z hz w hw hne
    apply Finset.disjoint_left.mpr
    intro x hzx hwx
    have h1 := (mem_realBall G z x (q : ℝ)).mp hzx
    have h2 := (mem_realBall G w x (q : ℝ)).mp hwx
    have htri : (G.dist z w : ℝ) ≤ (G.dist z x : ℝ)+(G.dist w x : ℝ) := by
      exact_mod_cast (show G.dist z w ≤ G.dist z x + G.dist w x by
        simpa only [SimpleGraph.dist_comm] using
          (hconn.dist_triangle (u := z) (v := x) (w := w)))
    have hs : (2*q : ℕ) < G.dist z w := hsep z hz w hw hne
    have hsr : (2 : ℝ)*(q : ℝ) < (G.dist z w : ℝ) := by exact_mod_cast hs
    linarith
  have hsub : Z.biUnion (fun z => realBall G z (q : ℝ)) ⊆
      realBall G v (R+(q : ℝ)) := by
    intro x hx
    obtain ⟨z, hz, hx⟩ := Finset.mem_biUnion.mp hx
    have hzR := (mem_realBall G v z R).mp (hZ hz)
    have hxq := (mem_realBall G z x (q : ℝ)).mp hx
    apply (mem_realBall G v x _).mpr
    have htri : (G.dist v x : ℝ) ≤ (G.dist v z : ℝ)+(G.dist z x : ℝ) := by
      exact_mod_cast (show G.dist v x ≤ G.dist v z+G.dist z x from hconn.dist_triangle)
    linarith
  rw [← Finset.card_biUnion hdis]
  exact Finset.card_le_card hsub

/-- Uniform two-sided ball counts imply the original all-real-scale cover
predicate. The lower count is only requested up to a genuine diameter bound. -/
theorem uniformCover_of_ball_counts {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s c C : ℝ}
    (hs : 0 ≤ s) (hc : 0 < c) (hC : 0 < C)
    (hconn : ConnectedFamily n G) (D : ℕ → ℝ)
    (hdiam : ∀ m v w, ((G m).dist v w : ℝ) ≤ D m)
    (hlower : ∀ m v t, 1 ≤ t → t ≤ D m →
      c*t^s ≤ ((realBall (G m) v t).card : ℝ))
    (hupper : ∀ m v t, 1 ≤ t →
      ((realBall (G m) v t).card : ℝ) ≤ C*t^s) : UniformCover n G s := by
  classical
  let K : ℝ := 1+C*4^s+(C/c)*8^s
  have h4 : 0 < (4:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) s
  have h8 : 0 < (8:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) s
  have hCc : 0 < C/c := div_pos hC hc
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨hconn, K, hK, ?_⟩
  intro m v r R hr hrR
  have hR : 0 < R := hr.trans hrR
  have hrat : 1 ≤ R/r := (one_lt_div hr).mpr hrR |>.le
  have hratpow : 1 ≤ (R/r)^s := Real.one_le_rpow hrat hs
  have hK1 : 1 ≤ K := by dsimp [K]; nlinarith [mul_pos hC h4, mul_pos hCc h8]
  have hK4 : C*4^s ≤ K := by dsimp [K]; nlinarith [mul_pos hCc h8]
  have hK8 : (C/c)*8^s ≤ K := by dsimp [K]; nlinarith [mul_pos hC h4]
  by_cases hlarge : D m ≤ r
  · refine ⟨{v}, ?_, ?_⟩
    · intro w _
      exact ⟨v, by simp, (hdiam m v w).trans hlarge⟩
    · simpa only [Finset.card_singleton, Nat.cast_one] using
        (show (1:ℝ) ≤ K*(R/r)^s from
          le_trans hK1 (le_mul_of_one_le_right hK.le hratpow))
  have hrD : r < D m := lt_of_not_ge hlarge
  by_cases hsmall : r < 4
  · by_cases hRsmall : R < 1
    · refine ⟨{v}, ?_, ?_⟩
      · intro w hw
        have hdist : (G m).dist v w = 0 := by
          have : ((G m).dist v w : ℝ) < 1 := hw.trans_lt hRsmall
          have : (G m).dist v w < 1 := by exact_mod_cast this
          omega
        have hvw : v=w := (hconn m).dist_eq_zero_iff.mp hdist
        exact ⟨v, by simp, by simpa only [hvw,SimpleGraph.dist_self,Nat.cast_zero] using hr.le⟩
      · simpa using (show (1:ℝ) ≤ K*(R/r)^s from
          le_trans hK1 (le_mul_of_one_le_right hK.le hratpow))
    · refine ⟨realBall (G m) v R, ?_, ?_⟩
      · intro w hw
        exact ⟨w, (mem_realBall _ _ _ _).mpr hw, by simpa only [SimpleGraph.dist_self,Nat.cast_zero] using hr.le⟩
      · have hR1 : 1 ≤ R := le_of_not_gt hRsmall
        have hbase : R ≤ 4*(R/r) := by
          calc
            R ≤ (4*R)/r := (le_div_iff₀ hr).mpr (by nlinarith)
            _ = 4*(R/r) := by ring
        have hp : R^s ≤ 4^s*(R/r)^s := by
          calc R^s ≤ (4*(R/r))^s := Real.rpow_le_rpow hR.le hbase hs
               _ = 4^s*(R/r)^s := Real.mul_rpow (by norm_num) (div_nonneg hR.le hr.le)
        calc
          _ ≤ C*R^s := hupper m v R hR1
          _ ≤ C*(4^s*(R/r)^s) := mul_le_mul_of_nonneg_left hp hC.le
          _ = (C*4^s)*(R/r)^s := by ring
          _ ≤ K*(R/r)^s := mul_le_mul_of_nonneg_right hK4 (Real.rpow_nonneg (div_nonneg hR.le hr.le) s)
  have hr4 : 4 ≤ r := le_of_not_gt hsmall
  let q : ℕ := ⌊r/2⌋₊
  have hqle : (q:ℝ) ≤ r/2 := Nat.floor_le (by linarith)
  have hqfloor : r/2 < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by
    have : (1:ℕ) ≤ q := Nat.le_floor (show ((1:ℕ):ℝ) ≤ r/2 by norm_num; linarith)
    exact_mod_cast this
  have hqpos : 0 < (q:ℝ) := by linarith
  have hqfour : r/4 ≤ (q:ℝ) := by linarith
  have hqD : (q:ℝ) ≤ D m := by linarith
  obtain ⟨Z,hZ,hsep,hcover⟩ := AssouadSeparatorProof.exists_separated_net
    (G m) (realBall (G m) v R) (2*q)
  refine ⟨Z, ?_, ?_⟩
  · intro w hw
    obtain ⟨z,hz,hzw⟩ := hcover w ((mem_realBall _ _ _ _).mpr hw)
    refine ⟨z,hz,?_⟩
    have : ((G m).dist z w : ℝ) ≤ (2:ℝ)*(q:ℝ) := by exact_mod_cast hzw
    linarith
  have hcount := packing_count (hconn m) v R q Z hZ hsep
  have hcountReal : (∑ z ∈ Z, ((realBall (G m) z (q:ℝ)).card : ℝ)) ≤
      ((realBall (G m) v (R+(q:ℝ))).card : ℝ) := by exact_mod_cast hcount
  have hlow : (Z.card:ℝ)*(c*(q:ℝ)^s) ≤
      (∑ z ∈ Z, ((realBall (G m) z (q:ℝ)).card : ℝ)) := by
    calc
      _ = ∑ _z ∈ Z, c*(q:ℝ)^s := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z _ => hlower m z (q:ℝ) hq1 hqD)
  have hR1 : 1 ≤ R+(q:ℝ) := by linarith
  have hRadius : R+(q:ℝ) ≤ 2*R := by linarith
  have hpow : (R+(q:ℝ))^s ≤ (2*R)^s :=
    Real.rpow_le_rpow (by positivity) hRadius hs
  have hprod : (Z.card:ℝ)*(c*(q:ℝ)^s) ≤ C*(2*R)^s :=
    hlow.trans (hcountReal.trans ((hupper m v _ hR1).trans
      (mul_le_mul_of_nonneg_left hpow hC.le)))
  have hqp : 0 < (q:ℝ)^s := Real.rpow_pos_of_pos hqpos s
  have hZbound : (Z.card:ℝ) ≤ (C/c)*((2*R)/(q:ℝ))^s := by
    have hprodDiv := (le_div_iff₀ (mul_pos hc hqp)).mpr hprod
    calc
      _ ≤ C*(2*R)^s/(c*(q:ℝ)^s) := hprodDiv
      _ = (C/c)*((2*R)/(q:ℝ))^s := by
        rw [Real.div_rpow (by positivity) hqpos.le]
        field_simp
  have hratio : (2*R)/(q:ℝ) ≤ 8*(R/r) := by
    apply (div_le_iff₀ hqpos).mpr
    calc
      2*R ≤ ((8*R)*(q:ℝ))/r := (le_div_iff₀ hr).mpr (by nlinarith)
      _ = 8*(R/r)*(q:ℝ) := by ring
  have hpowratio : ((2*R)/(q:ℝ))^s ≤ 8^s*(R/r)^s := by
    calc
      _ ≤ (8*(R/r))^s := Real.rpow_le_rpow (by positivity) hratio hs
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  calc
    _ ≤ (C/c)*((2*R)/(q:ℝ))^s := hZbound
    _ ≤ (C/c)*(8^s*(R/r)^s) := mul_le_mul_of_nonneg_left hpowratio hCc.le
    _ = ((C/c)*8^s)*(R/r)^s := by ring
    _ ≤ K*(R/r)^s := mul_le_mul_of_nonneg_right hK8 (by positivity)

theorem realBall_eq_natBall {N : ℕ} (G : SimpleGraph (Fin N))
    (v : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    realBall G v t = AssouadSeparatorProof.ball G v ⌊t⌋₊ := by
  classical
  ext w
  simp only [mem_realBall,AssouadSeparatorProof.mem_ball]
  exact (Nat.le_floor_iff ht).symm

/-- Wrapper for native integer graph-ball estimates, retaining a uniform
constant and requiring lower bounds only through the actual finite diameter. -/
theorem uniformCover_of_nat_ball_counts {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s c C : ℝ}
    (hs : 0 ≤ s) (hc : 0 < c) (hC : 0 < C)
    (hconn : ConnectedFamily n G) (D : ℕ → ℕ)
    (hdiam : ∀ m v w, (G m).dist v w ≤ D m)
    (hlower : ∀ m v t, 1 ≤ t → t ≤ D m →
      c*(t:ℝ)^s ≤ ((AssouadSeparatorProof.ball (G m) v t).card : ℝ))
    (hupper : ∀ m v t, 1 ≤ t →
      ((AssouadSeparatorProof.ball (G m) v t).card : ℝ) ≤ C*(t:ℝ)^s) :
    UniformCover n G s := by
  have h2 : 0 < (2:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) s
  apply uniformCover_of_ball_counts hs (div_pos hc h2) hC hconn (fun m => (D m:ℝ))
  · intro m v w
    exact_mod_cast hdiam m v w
  · intro m v t ht htD
    have ht0 : 0 ≤ t := by linarith
    let q : ℕ := ⌊t⌋₊
    have hq1 : 1 ≤ q := (Nat.one_le_floor_iff t).mpr ht
    have hq1r : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq1
    have hqle : (q:ℝ) ≤ t := Nat.floor_le ht0
    have hqD : q ≤ D m := by exact_mod_cast hqle.trans htD
    have htq : t ≤ 2*(q:ℝ) := by
      have := Nat.lt_floor_add_one t
      change t < (q:ℝ)+1 at this
      linarith
    have hpow : t^s ≤ (2:ℝ)^s*(q:ℝ)^s := by
      calc
        _ ≤ (2*(q:ℝ))^s := Real.rpow_le_rpow ht0 htq hs
        _ = _ := Real.mul_rpow (by norm_num) (by positivity)
    rw [realBall_eq_natBall _ _ _ ht0]
    calc
      _ ≤ (c/(2:ℝ)^s)*((2:ℝ)^s*(q:ℝ)^s) :=
        mul_le_mul_of_nonneg_left hpow (div_pos hc h2).le
      _ = c*(q:ℝ)^s := by field_simp
      _ ≤ _ := hlower m v q hq1 hqD
  · intro m v t ht
    have ht0 : 0 ≤ t := by linarith
    have hq1 : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
    rw [realBall_eq_natBall _ _ _ ht0]
    calc
      _ ≤ C*(⌊t⌋₊:ℝ)^s := hupper m v _ hq1
      _ ≤ C*t^s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.floor_le ht0) hs) hC.le

end FractionalDimension.AhlforsCovering