import FractionalDimension.MetricTransport
import FractionalDimension.AhlforsCovering

namespace FractionalDimension.MetricTransport

/-- The actual graph of finite nonempty cliques replacing the base vertices. -/
def cliqueBlowup {V W : Type*} (H : SimpleGraph W) (π : V → W) : SimpleGraph V where
  Adj a b := a≠b ∧ (π a=π b ∨ H.Adj (π a) (π b))
  symm := by
    constructor
    intro a b hab
    exact ⟨Ne.symm hab.1, hab.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

theorem cliqueBlowup_adj_of_base_adj {V W : Type*} {H : SimpleGraph W}
    (π : V → W) {a b : V} (h : H.Adj (π a) (π b)) :
    (cliqueBlowup H π).Adj a b := by
  refine ⟨?_,Or.inr h⟩
  intro hab
  subst b
  rcases H.loopless with ⟨hloop⟩
  exact hloop _ h

/-- Every base walk has an actual lift with prescribed endpoints, with exactly
one possible extra edge when the base walk is trivial. -/
theorem cliqueBlowup_lift_walk {V W : Type*} {H : SimpleGraph W}
    (π : V → W) (hπ : Function.Surjective π) {u v : W} (p : H.Walk u v) :
    ∀ a b, π a=u → π b=v → ∃ q : (cliqueBlowup H π).Walk a b,
      q.length ≤ max 1 p.length := by
  classical
  induction p with
  | nil =>
    intro a b ha hb
    by_cases hab : a=b
    · subst b
      exact ⟨.nil,by simp⟩
    · have hadj : (cliqueBlowup H π).Adj a b := ⟨hab,Or.inl (ha.trans hb.symm)⟩
      exact ⟨hadj.toWalk,by simp⟩
  | @cons u v w huv p ih =>
    intro a b ha hb
    by_cases hz : p.length=0
    · have hvw : v=w := p.eq_of_length_eq_zero hz
      have hadj : H.Adj (π a) (π b) := by simpa only [ha,hb,←hvw] using huv
      exact ⟨(cliqueBlowup_adj_of_base_adj π hadj).toWalk,by simp⟩
    · obtain ⟨c,hc⟩ := hπ v
      obtain ⟨q,hq⟩ := ih c b hc hb
      have hadj : H.Adj (π a) (π c) := by simpa only [ha,hc] using huv
      refine ⟨q.cons (cliqueBlowup_adj_of_base_adj π hadj),?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      have hp : 1 ≤ p.length := by omega
      rw [max_eq_right hp] at hq
      omega

theorem cliqueBlowup_connected {V W : Type*} {H : SimpleGraph W}
    (π : V → W) (hπ : Function.Surjective π) (hH : H.Connected) :
    (cliqueBlowup H π).Connected := by
  haveI : Nonempty W := hH.nonempty
  haveI : Nonempty V := by
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨v,_⟩ := hπ w
    exact ⟨v⟩
  refine { preconnected := ?_ }
  intro a b
  obtain ⟨p,_⟩ := (hH (π a) (π b)).exists_walk_length_eq_dist
  obtain ⟨q,_⟩ := cliqueBlowup_lift_walk π hπ p a b rfl rfl
  exact ⟨q⟩

/-- A nontrivial base distance is unchanged; two distinct vertices in the same
fiber have distance one. These bounds are obtained from actual lifted walks. -/
theorem cliqueBlowup_dist_bounds {V W : Type*} {H : SimpleGraph W}
    (π : V → W) (hπ : Function.Surjective π) (hH : H.Connected) (a b : V) :
    H.dist (π a) (π b) ≤ (cliqueBlowup H π).dist a b ∧
    (cliqueBlowup H π).dist a b ≤ max 1 (H.dist (π a) (π b)) := by
  have hG := cliqueBlowup_connected π hπ hH
  constructor
  · exact dist_le_of_adj_or_eq (G := cliqueBlowup H π) (H := H) π (fun h => h.2) (hG a b)
  · obtain ⟨p,hp⟩ := (hH (π a) (π b)).exists_walk_length_eq_dist
    obtain ⟨q,hq⟩ := cliqueBlowup_lift_walk π hπ p a b rfl rfl
    exact (SimpleGraph.dist_le q).trans (by simpa only [hp] using hq)

noncomputable def preimageFinset {N M : ℕ} (π : Fin N → Fin M)
    (U : Finset (Fin M)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun a => π a∈U)

/-- Counting uses the actual projection fibers, including every physical site. -/
theorem preimageFinset_card_le {N M : ℕ} (π : Fin N → Fin M)
    (ν : ℕ) (hν : ∀ z, (Finset.univ.filter (fun a => π a=z)).card≤ν)
    (U : Finset (Fin M)) : (preimageFinset π U).card ≤ ν*U.card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ U π
  calc
    _ = ∑ z ∈ U, (Finset.univ.filter (fun a => π a=z)).card := h.symm
    _ ≤ ∑ _z ∈ U, ν := Finset.sum_le_sum (fun z _ => hν z)
    _ = ν*U.card := by simp [mul_comm]

/-- Replacing each vertex by a nonempty uniformly bounded clique preserves the
same uniform Assouad exponent, with every real scale checked explicitly. -/
theorem uniformCover_cliqueBlowup {n n₀ : ℕ → ℕ}
    {H : (m : ℕ) → SimpleGraph (Fin (n₀ m))} {s : ℝ}
    (hs : 0≤s) (hcover : UniformCover n₀ H s)
    (π : (m : ℕ) → Fin (n m) → Fin (n₀ m))
    (hπ : ∀ m, Function.Surjective (π m)) (ν : ℕ)
    (hν : ∀ m z, (Finset.univ.filter (fun a => π m a=z)).card≤ν) :
    UniformCover n (fun m => cliqueBlowup (H m) (π m)) s := by
  classical
  obtain ⟨hconn,C,hC,hcov⟩ := hcover
  let K : ℝ := 1+C+(ν:ℝ)*C*3^s
  have h3 : 0<(3:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) s
  have hνC : 0≤(ν:ℝ)*C*3^s := by positivity
  have hK : 0<K := by dsimp [K]; linarith
  have hK1 : 1≤K := by dsimp [K]; linarith
  have hKC : C≤K := by dsimp [K]; linarith
  have hKν : (ν:ℝ)*C*3^s≤K := by dsimp [K]; linarith
  have hGconn : ConnectedFamily n (fun m => cliqueBlowup (H m) (π m)) :=
    fun m => cliqueBlowup_connected (π m) (hπ m) (hconn m)
  refine ⟨hGconn,K,hK,?_⟩
  intro m a r R hr hrR
  have hR : 0<R := hr.trans hrR
  have hrat : 1≤R/r := (one_lt_div hr).mpr hrR |>.le
  have hratpow : 1≤(R/r)^s := Real.one_le_rpow hrat hs
  have hRrat : 0≤(R/r)^s := by positivity
  by_cases hr1 : 1≤r
  · obtain ⟨Z,hZ,hcard⟩ := hcov m (π m a) r R hr hrR
    let σ : Fin (n₀ m) → Fin (n m) := fun z => Classical.choose (hπ m z)
    have hσ : ∀ z, π m (σ z)=z := fun z => Classical.choose_spec (hπ m z)
    refine ⟨Z.image σ,?_,?_⟩
    · intro b hb
      have hbase : ((H m).dist (π m a) (π m b):ℝ)≤R :=
        (show ((H m).dist (π m a) (π m b):ℝ)≤
          ((cliqueBlowup (H m) (π m)).dist a b:ℝ) by
          exact_mod_cast (cliqueBlowup_dist_bounds (π m) (hπ m) (hconn m) a b).1).trans hb
      obtain ⟨z,hz,hzb⟩ := hZ (π m b) hbase
      refine ⟨σ z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
      have hbound := (cliqueBlowup_dist_bounds (π m) (hπ m) (hconn m) (σ z) b).2
      have hboundReal : ((cliqueBlowup (H m) (π m)).dist (σ z) b:ℝ)≤
          max 1 ((H m).dist z (π m b):ℝ) := by
        simpa only [Nat.cast_max,Nat.cast_one,hσ] using
          (show ((cliqueBlowup (H m) (π m)).dist (σ z) b:ℝ)≤
            (max 1 ((H m).dist (π m (σ z)) (π m b)):ℕ) by exact_mod_cast hbound)
      exact hboundReal.trans (max_le hr1 hzb)
    · calc
        ((Z.image σ).card:ℝ) ≤ (Z.card:ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ C*(R/r)^s := hcard
        _ ≤ K*(R/r)^s := mul_le_mul_of_nonneg_right hKC hRrat
  have hrsmall : r<1 := lt_of_not_ge hr1
  by_cases hRsmall : R<1
  · refine ⟨{a},?_,?_⟩
    · intro b hb
      have hzero : (cliqueBlowup (H m) (π m)).dist a b=0 := by
        have hlt : (cliqueBlowup (H m) (π m)).dist a b<1 := by
          exact_mod_cast (hb.trans_lt hRsmall)
        omega
      exact ⟨a,by simp,by simpa only [hzero,Nat.cast_zero] using hr.le⟩
    · simpa using (show (1:ℝ)≤K*(R/r)^s from
        hK1.trans (le_mul_of_one_le_right hK.le hratpow))
  have hR1 : 1≤R := le_of_not_gt hRsmall
  obtain ⟨Z,hZ,hcard⟩ := hcov m (π m a) (1/3) R (by norm_num) (by linarith)
  let U := AhlforsCovering.realBall (cliqueBlowup (H m) (π m)) a R
  have hsub : U⊆preimageFinset (π m) Z := by
    intro b hb
    have hbR := (AhlforsCovering.mem_realBall _ _ _ _).mp hb
    have hbase : ((H m).dist (π m a) (π m b):ℝ)≤R :=
      (show ((H m).dist (π m a) (π m b):ℝ)≤
        ((cliqueBlowup (H m) (π m)).dist a b:ℝ) by
        exact_mod_cast (cliqueBlowup_dist_bounds (π m) (hπ m) (hconn m) a b).1).trans hbR
    obtain ⟨z,hz,hzb⟩ := hZ (π m b) hbase
    have hzero : (H m).dist z (π m b)=0 := by
      have hlt : (H m).dist z (π m b)<1 := by
        exact_mod_cast (show ((H m).dist z (π m b):ℝ)<1 by linarith)
      omega
    have heq : z=π m b := (hconn m).dist_eq_zero_iff.mp hzero
    simpa only [preimageFinset,Finset.mem_filter,Finset.mem_univ,true_and,←heq] using hz
  refine ⟨U,?_,?_⟩
  · intro b hb
    exact ⟨b,(AhlforsCovering.mem_realBall _ _ _ _).mpr hb,
      by simpa only [SimpleGraph.dist_self,Nat.cast_zero] using hr.le⟩
  have hUR : (U.card:ℝ)≤(ν:ℝ)*(Z.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (preimageFinset_card_le (π m) ν (hν m) Z)
  have hRle : R≤R/r := by
    apply (le_div_iff₀ hr).mpr
    nlinarith
  have hp : R^s≤(R/r)^s := Real.rpow_le_rpow hR.le hRle hs
  calc
    _ ≤ (ν:ℝ)*(Z.card:ℝ) := hUR
    _ ≤ (ν:ℝ)*(C*(R/(1/3))^s) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ((ν:ℝ)*C*3^s)*R^s := by
      rw [show R/(1/3)=3*R by ring,Real.mul_rpow (by norm_num) hR.le]
      ring
    _ ≤ ((ν:ℝ)*C*3^s)*(R/r)^s := mul_le_mul_of_nonneg_left hp hνC
    _ ≤ K*(R/r)^s := mul_le_mul_of_nonneg_right hKν hRrat

end FractionalDimension.MetricTransport