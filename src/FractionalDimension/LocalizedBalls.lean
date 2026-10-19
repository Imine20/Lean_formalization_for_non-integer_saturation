import FractionalDimension.Correctability
import FractionalDimension.Covering

/-! Exact local balls, spheres, and expansion for arbitrary generating lists.
No generator weight, degree, independence, or participation condition is used. -/

namespace FractionalDimension.LocalizedBound

variable {n : ℕ}

noncomputable def ball (G : SimpleGraph (Fin n)) (q : Fin n) (r : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => G.dist q v ≤ r)

noncomputable def sphere (G : SimpleGraph (Fin n)) (q : Fin n) (r : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => G.dist q v = r)

@[simp] theorem mem_ball (G : SimpleGraph (Fin n)) (q v : Fin n) (r : ℕ) :
    v ∈ ball G q r ↔ G.dist q v ≤ r := by
  classical
  simp [ball]

@[simp] theorem mem_sphere (G : SimpleGraph (Fin n)) (q v : Fin n) (r : ℕ) :
    v ∈ sphere G q r ↔ G.dist q v = r := by
  classical
  simp [sphere]

theorem ball_zero (G : SimpleGraph (Fin n)) (hconn : G.Connected) (q : Fin n) :
    ball G q 0 = {q} := by
  classical
  ext v
  simp only [mem_ball, Nat.le_zero, hconn.dist_eq_zero_iff, Finset.mem_singleton]
  exact eq_comm

theorem ball_succ (G : SimpleGraph (Fin n)) (q : Fin n) (r : ℕ) :
    ball G q (r+1) = ball G q r ∪ sphere G q (r+1) := by
  classical
  ext v
  simp only [mem_ball, Finset.mem_union, mem_sphere]
  omega

theorem ball_mono (G : SimpleGraph (Fin n)) (q : Fin n) {r s : ℕ}
    (hrs : r ≤ s) : ball G q r ⊆ ball G q s := by
  intro v hv
  exact (mem_ball G q v s).mpr (((mem_ball G q v r).mp hv).trans hrs)

theorem outer_neighbors_in_sphere (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (q : Fin n) (r : ℕ) :
    ∀ u ∈ ball G q r, ∀ v, v ∉ ball G q r → G.Adj u v →
      v ∈ sphere G q (r+1) := by
  intro u hu v hv hadj
  have hdu := (mem_ball G q u r).mp hu
  have hdv : ¬G.dist q v ≤ r := by simpa only [mem_ball] using hv
  have hstep : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have htri : G.dist q v ≤ G.dist q u + G.dist u v := hconn.dist_triangle
  apply (mem_sphere G q v (r+1)).mpr
  omega

/-- A small singleton and successively small spheres imply correctable balls.
This uses the actual graph of the full, possibly redundant presentation. -/
theorem correctable_ball_of_small_spheres {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (hconn : P.graph.Connected)
    (d R : ℕ) (hd : C.DistanceAtLeast d) (hd1 : 1 < d)
    (hsmall : ∀ q s, 1 ≤ s → s ≤ R → (sphere P.graph q s).card < d) :
    ∀ q r, r ≤ R → C.Correctable (ball P.graph q r) := by
  classical
  intro q r
  induction r with
  | zero =>
    intro _
    rw [ball_zero P.graph hconn q]
    exact C.correctable_of_card_lt_distance d hd {q} (by simpa using hd1)
  | succ r ih =>
    intro hr
    rw [ball_succ]
    exact P.correctable_union_of_boundary (ih (by omega))
      (C.correctable_of_card_lt_distance d hd _ (hsmall q (r+1) (by omega) hr))
      (outer_neighbors_in_sphere P.graph hconn q r)

/-- The proposition's power-law upper-sphere hypothesis supplies every layer.
There is no lower-sphere or check-weight hypothesis. -/
theorem correctable_ball_of_sphere_power_bound {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (hconn : P.graph.Connected)
    (d R : ℕ) (hd : C.DistanceAtLeast d) (hd1 : 1 < d)
    (Cs a : ℝ) (hCs : 0 ≤ Cs) (ha : 0 ≤ a)
    (hupper : ∀ q s, 1 ≤ s → s ≤ R →
      ((sphere P.graph q s).card : ℝ) ≤ Cs*(s:ℝ)^a)
    (hsmall : Cs*(R:ℝ)^a < (d:ℝ)) :
    ∀ q r, r ≤ R → C.Correctable (ball P.graph q r) := by
  apply correctable_ball_of_small_spheres P hconn d R hd hd1
  intro q s hs hsR
  have hp : (s:ℝ)^a ≤ (R:ℝ)^a :=
    Real.rpow_le_rpow (Nat.cast_nonneg s) (by exact_mod_cast hsR) ha
  have hlt : ((sphere P.graph q s).card : ℝ) < (d:ℝ) :=
    (hupper q s hs hsR).trans_lt
      ((mul_le_mul_of_nonneg_left hp hCs).trans_lt hsmall)
  exact_mod_cast hlt

end FractionalDimension.LocalizedBound