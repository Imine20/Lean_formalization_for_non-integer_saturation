import FractionalDimension.CarrierGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Exact metric and sphere transfer for the actual clique blowup

The graph is defined by its supports: each fiber is a clique, and distinct
fibers are completely joined exactly when their base cells are adjacent.
No distance equality or quasi-isometry is assumed.
-/

open scoped BigOperators

namespace FractionalDimension.CliqueBlowupSpheres

attribute [local instance] Classical.propDecidable

/-- The actual clique blowup of a simple graph by arbitrary fibers. -/
def blowupGraph {C : Type*} (G : SimpleGraph C) (Q : C → Type*) :
    SimpleGraph (Σ c, Q c) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ G.Adj u.1 v.1)
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr hadj.symm
  loopless := by constructor; intro u h; exact h.1 rfl

/-- Any choice of one point from each fiber gives an actual graph homomorphism. -/
def sectionHom {C : Type*} (G : SimpleGraph C) (Q : C → Type*)
    (chosen : ∀ c, Q c) : G →g blowupGraph G Q where
  toFun c := ⟨c, chosen c⟩
  map_rel' := by
    intro c d h
    refine ⟨?_, Or.inr h⟩
    intro heq
    exact h.ne (congrArg Sigma.fst heq)

/-- Every base walk between distinct cells lifts with exactly the same length
and the prescribed endpoints, not just with arbitrary fiber representatives. -/
theorem exists_lift_walk {C : Type*} {G : SimpleGraph C} {Q : C → Type*}
    [∀ c, Nonempty (Q c)] (u v : Σ c, Q c) (hne : u.1 ≠ v.1)
    (p : G.Walk u.1 v.1) :
    ∃ q : (blowupGraph G Q).Walk u v, q.length = p.length := by
  classical
  rcases u with ⟨c, x⟩
  rcases v with ⟨d, y⟩
  let defaults : ∀ c, Q c := fun c => Classical.choice (inferInstance : Nonempty (Q c))
  let chosen : ∀ c, Q c := Function.update (Function.update defaults c x) d y
  let f := sectionHom G Q chosen
  have hc : f c = (⟨c, x⟩ : Σ c, Q c) := by
    change (⟨c, chosen c⟩ : Σ c, Q c) = ⟨c, x⟩
    simp [chosen, hne, Ne.symm hne]
  have hd : f d = (⟨d, y⟩ : Σ c, Q c) := by
    change (⟨d, chosen d⟩ : Σ c, Q c) = ⟨d, y⟩
    simp [chosen]
  refine ⟨(p.map f).copy hc hd, ?_⟩
  simp

/-- All blowup vertices are genuinely connected when the base and fibers are. -/
theorem blowup_connected {C : Type*} {G : SimpleGraph C} {Q : C → Type*}
    [∀ c, Nonempty (Q c)] (hG : G.Connected) : (blowupGraph G Q).Connected := by
  classical
  haveI : Nonempty C := hG.nonempty
  haveI : Nonempty (Σ c, Q c) :=
    ⟨⟨Classical.choice (inferInstance : Nonempty C), Classical.choice inferInstance⟩⟩
  refine ⟨?_⟩
  intro u v
  by_cases heq : u = v
  · subst v
    exact SimpleGraph.Reachable.refl u
  by_cases hcell : u.1 = v.1
  · exact (show (blowupGraph G Q).Adj u v from ⟨heq, Or.inl hcell⟩).reachable
  obtain ⟨p⟩ := hG u.1 v.1
  obtain ⟨q, _⟩ := exists_lift_walk u v hcell p
  exact q.reachable

/-- Projecting a blowup walk may introduce held steps; nevertheless the base
distance is bounded by its actual length, without assuming a graph homomorphism. -/
theorem base_dist_le_walk_length {C : Type*} {G : SimpleGraph C} {Q : C → Type*}
    (hG : G.Connected) {u v : Σ c, Q c} (p : (blowupGraph G Q).Walk u v) :
    G.dist u.1 v.1 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have hstep : G.dist u.1 w.1 ≤ 1 := by
      rcases h.2 with hcell | hadj
      · rw [hcell, SimpleGraph.dist_self]
        omega
      · exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    calc
      G.dist u.1 v.1 ≤ G.dist u.1 w.1 + G.dist w.1 v.1 := hG.dist_triangle
      _ ≤ 1 + p.length := Nat.add_le_add hstep ih
      _ = (SimpleGraph.Walk.cons h p).length := by simp [Nat.add_comm]

/-- Distinct cells have exactly the same graph distance before and after blowup. -/
theorem dist_eq_base_of_different_fibers {C : Type*} {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Nonempty (Q c)] (hG : G.Connected)
    (u v : Σ c, Q c) (hne : u.1 ≠ v.1) :
    (blowupGraph G Q).dist u v = G.dist u.1 v.1 := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u.1 v.1
    obtain ⟨q, hq⟩ := exists_lift_walk u v hne p
    exact (SimpleGraph.dist_le q).trans_eq (hq.trans hp)
  · obtain ⟨q, hq⟩ := (blowup_connected (Q := Q) hG).exists_walk_length_eq_dist u v
    simpa only [hq] using base_dist_le_walk_length hG q

/-- Distinct vertices in a single fiber are at exact distance one. -/
theorem dist_eq_one_of_same_fiber {C : Type*} {G : SimpleGraph C}
    {Q : C → Type*} (u v : Σ c, Q c) (hne : u ≠ v) (hcell : u.1 = v.1) :
    (blowupGraph G Q).dist u v = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hne, Or.inl hcell⟩


/-- The exact integer-distance sphere in any finite simple graph. -/
noncomputable def sphere {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.dist u v = r)

@[simp] theorem mem_sphere {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) (r : ℕ) :
    v ∈ sphere G u r ↔ G.dist u v = r := by
  classical
  simp [sphere]

/-- All actual vertices in one specified fiber. -/
noncomputable def fiber {C : Type*} (Q : C → Type*) [∀ c, Fintype (Q c)]
    (c : C) : Finset (Σ c, Q c) := by
  classical
  exact ({c} : Finset C).sigma (fun d => (Finset.univ : Finset (Q d)))

@[simp] theorem mem_fiber {C : Type*} (Q : C → Type*) [∀ c, Fintype (Q c)]
    (c : C) (u : Σ c, Q c) : u ∈ fiber Q c ↔ u.1 = c := by
  classical
  simp [fiber]

@[simp] theorem fiber_card {C : Type*} (Q : C → Type*) [∀ c, Fintype (Q c)]
    (c : C) : (fiber Q c).card = Fintype.card (Q c) := by
  classical
  rw [fiber, Finset.card_sigma]
  simp

/-- At radius at least two the sphere is exactly the dependent union of the
entire fibers over the base sphere. This is an equality of actual vertex sets. -/
theorem sphere_eq_sigma {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r : ℕ) (hr : 2 ≤ r) :
    sphere (blowupGraph G Q) u r =
      (sphere G u.1 r).sigma (fun c => (Finset.univ : Finset (Q c))) := by
  classical
  ext v
  simp only [mem_sphere, Finset.mem_sigma, Finset.mem_univ, and_true]
  by_cases hcell : u.1 = v.1
  · by_cases heq : u = v
    · subst v
      simp only [SimpleGraph.dist_self]
    · rw [dist_eq_one_of_same_fiber u v heq hcell, hcell, SimpleGraph.dist_self]
      omega
  · rw [dist_eq_base_of_different_fibers hG u v hcell]

/-- At radius one there is exactly one additional contribution: all other
vertices in the root's own fiber. -/
theorem sphere_one_eq_union {C : Type*} [Fintype C] (G : SimpleGraph C)
    (Q : C → Type*) [∀ c, Fintype (Q c)] (u : Σ c, Q c) :
    sphere (blowupGraph G Q) u 1 =
      (sphere G u.1 1).sigma (fun c => (Finset.univ : Finset (Q c))) ∪
        (fiber Q u.1).erase u := by
  classical
  ext v
  simp only [mem_sphere, Finset.mem_union, Finset.mem_sigma, Finset.mem_univ,
    and_true, Finset.mem_erase, mem_fiber]
  constructor
  · intro h
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h
    rcases hadj.2 with hcell | hbase
    · exact Or.inr ⟨hadj.1.symm, hcell.symm⟩
    · exact Or.inl (SimpleGraph.dist_eq_one_iff_adj.mpr hbase)
  · intro h
    rcases h with hbase | hown
    · have hadj := SimpleGraph.dist_eq_one_iff_adj.mp hbase
      have hne : u ≠ v := fun heq => hadj.ne (congrArg Sigma.fst heq)
      exact SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hne, Or.inr hadj⟩
    · exact SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hown.1.symm, Or.inl hown.2.symm⟩

/-- The two radius-one contributions are genuinely disjoint. -/
theorem sphere_one_parts_disjoint {C : Type*} [Fintype C] (G : SimpleGraph C)
    (Q : C → Type*) [∀ c, Fintype (Q c)] (u : Σ c, Q c) :
    Disjoint ((sphere G u.1 1).sigma (fun c => (Finset.univ : Finset (Q c))))
      ((fiber Q u.1).erase u) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hbase hown
  have hdist : G.dist u.1 v.1 = 1 := by
    simpa only [Finset.mem_sigma, mem_sphere, Finset.mem_univ, and_true] using hbase
  have hcell : v.1 = u.1 := (mem_fiber Q u.1 v).mp (Finset.mem_erase.mp hown).2
  rw [hcell, SimpleGraph.dist_self] at hdist
  omega

/-- Exact sphere cardinality at every radius at least two. -/
theorem sphere_card_eq_sum {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r : ℕ) (hr : 2 ≤ r) :
    (sphere (blowupGraph G Q) u r).card =
      ∑ c ∈ sphere G u.1 r, Fintype.card (Q c) := by
  classical
  rw [sphere_eq_sigma hG u r hr, Finset.card_sigma]
  simp

/-- Exact radius-one formula, including the root fiber minus the root itself. -/
theorem sphere_one_card_eq {C : Type*} [Fintype C] (G : SimpleGraph C)
    (Q : C → Type*) [∀ c, Fintype (Q c)] (u : Σ c, Q c) :
    (sphere (blowupGraph G Q) u 1).card =
      (∑ c ∈ sphere G u.1 1, Fintype.card (Q c)) + (Fintype.card (Q u.1) - 1) := by
  classical
  rw [sphere_one_eq_union G Q u,
    Finset.card_union_of_disjoint (sphere_one_parts_disjoint G Q u), Finset.card_sigma,
    Finset.card_erase_of_mem (show u ∈ fiber Q u.1 by simp)]
  simp

/-- Nonempty fibers never decrease the number of vertices over a finite cell set. -/
theorem fiber_sum_lower {C : Type*} (Q : C → Type*)
    [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)] (S : Finset C) :
    S.card ≤ ∑ c ∈ S, Fintype.card (Q c) := by
  calc
    S.card = ∑ _c ∈ S, 1 := by simp
    _ ≤ ∑ c ∈ S, Fintype.card (Q c) := by
      apply Finset.sum_le_sum
      intro c _
      exact Nat.succ_le_of_lt Fintype.card_pos

/-- Uniformly bounded fibers multiply cardinalities by at most the same bound. -/
theorem fiber_sum_upper {C : Type*} (Q : C → Type*)
    [∀ c, Fintype (Q c)] (S : Finset C) (nu : ℕ)
    (hnu : ∀ c, Fintype.card (Q c) ≤ nu) :
    (∑ c ∈ S, Fintype.card (Q c)) ≤ nu * S.card := by
  calc
    (∑ c ∈ S, Fintype.card (Q c)) ≤ ∑ _c ∈ S, nu := by
      exact Finset.sum_le_sum (fun c _ => hnu c)
    _ = nu * S.card := by simp [Nat.mul_comm]

/-- Exact sphere transfer bounds at every nonmicroscopic radius. -/
theorem sphere_card_bounds {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r nu : ℕ) (hr : 2 ≤ r)
    (hnu : ∀ c, Fintype.card (Q c) ≤ nu) :
    (sphere G u.1 r).card ≤ (sphere (blowupGraph G Q) u r).card ∧
      (sphere (blowupGraph G Q) u r).card ≤ nu * (sphere G u.1 r).card := by
  rw [sphere_card_eq_sum hG u r hr]
  exact ⟨fiber_sum_lower Q _, fiber_sum_upper Q _ nu hnu⟩

/-- The base-sphere lower bound also holds at radius one. -/
theorem sphere_card_lower {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r : ℕ) (hr : 1 ≤ r) :
    (sphere G u.1 r).card ≤ (sphere (blowupGraph G Q) u r).card := by
  by_cases hrone : r = 1
  · subst r
    rw [sphere_one_card_eq G Q u]
    exact (fiber_sum_lower Q _).trans (Nat.le_add_right _ _)
  · have hrtwo : 2 ≤ r := by omega
    rw [sphere_card_eq_sum hG u r hrtwo]
    exact fiber_sum_lower Q _

/-- The extra microscopic term is bounded by one further fiber. -/
theorem sphere_one_card_upper {C : Type*} [Fintype C] (G : SimpleGraph C)
    (Q : C → Type*) [∀ c, Fintype (Q c)] (u : Σ c, Q c) (nu : ℕ)
    (hnu : ∀ c, Fintype.card (Q c) ≤ nu) :
    (sphere (blowupGraph G Q) u 1).card ≤ nu * ((sphere G u.1 1).card + 1) := by
  rw [sphere_one_card_eq G Q u]
  have hsum := fiber_sum_upper Q (sphere G u.1 1) nu hnu
  have hown : Fintype.card (Q u.1) - 1 ≤ nu := (Nat.sub_le _ _).trans (hnu u.1)
  calc
    (∑ c ∈ sphere G u.1 1, Fintype.card (Q c)) + (Fintype.card (Q u.1) - 1) ≤
        nu * (sphere G u.1 1).card + nu := Nat.add_le_add hsum hown
    _ = nu * ((sphere G u.1 1).card + 1) := by ring

/-- Pointwise real-power sphere estimates transfer to the actual blowup,
including radius one. The upper constant is enlarged only by the explicit
microscopic own-fiber contribution; any real exponent is allowed. -/
theorem transfer_sphere_power_bounds {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r nu : ℕ) (hr : 1 ≤ r)
    (hnu : ∀ c, Fintype.card (Q c) ≤ nu) (p lower upper : ℝ)
    (hlower : lower * (r : ℝ) ^ p ≤ ((sphere G u.1 r).card : ℝ))
    (hupper : ((sphere G u.1 r).card : ℝ) ≤ upper * (r : ℝ) ^ p) :
    lower * (r : ℝ) ^ p ≤ ((sphere (blowupGraph G Q) u r).card : ℝ) ∧
      ((sphere (blowupGraph G Q) u r).card : ℝ) ≤
        (nu : ℝ) * (upper + 1) * (r : ℝ) ^ p := by
  constructor
  · apply hlower.trans
    exact_mod_cast sphere_card_lower hG u r hr
  · by_cases hrone : r = 1
    · subst r
      have hmicro : ((sphere (blowupGraph G Q) u 1).card : ℝ) ≤
          (nu : ℝ) * (((sphere G u.1 1).card : ℝ) + 1) := by
        exact_mod_cast sphere_one_card_upper G Q u nu hnu
      have hbase : ((sphere G u.1 1).card : ℝ) ≤ upper := by simpa using hupper
      have hstep := mul_le_mul_of_nonneg_left (add_le_add_left hbase 1)
        (show (0 : ℝ) ≤ nu by positivity)
      simpa using hmicro.trans hstep
    · have hrtwo : 2 ≤ r := by omega
      have hcard : ((sphere (blowupGraph G Q) u r).card : ℝ) ≤
          (nu : ℝ) * ((sphere G u.1 r).card : ℝ) := by
        exact_mod_cast (sphere_card_bounds hG u r nu hrtwo hnu).2
      have hnupos : (0 : ℝ) ≤ nu := by positivity
      have hpow : (0 : ℝ) ≤ (r : ℝ) ^ p := Real.rpow_nonneg (by positivity) p
      calc
        ((sphere (blowupGraph G Q) u r).card : ℝ) ≤
            (nu : ℝ) * ((sphere G u.1 r).card : ℝ) := hcard
        _ ≤ (nu : ℝ) * (upper * (r : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hupper hnupos
        _ ≤ (nu : ℝ) * ((upper + 1) * (r : ℝ) ^ p) := by
          apply mul_le_mul_of_nonneg_left _ hnupos
          exact mul_le_mul_of_nonneg_right (by linarith) hpow
        _ = (nu : ℝ) * (upper + 1) * (r : ℝ) ^ p := by ring

/-- Closed integer-radius balls, for the exact physical graph transfer. -/
noncomputable def ball {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.dist u v ≤ r)

@[simp] theorem mem_ball {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) (r : ℕ) :
    v ∈ ball G u r ↔ G.dist u v ≤ r := by
  classical
  simp [ball]

/-- At every radius at least one, closed balls contain exactly the whole
fibers over the corresponding base ball, including the root fiber. -/
theorem ball_eq_sigma {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r : ℕ) (hr : 1 ≤ r) :
    ball (blowupGraph G Q) u r =
      (ball G u.1 r).sigma (fun c => (Finset.univ : Finset (Q c))) := by
  classical
  ext v
  simp only [mem_ball, Finset.mem_sigma, Finset.mem_univ, and_true]
  by_cases hcell : u.1 = v.1
  · by_cases heq : u = v
    · subst v
      simp only [SimpleGraph.dist_self]
    · rw [dist_eq_one_of_same_fiber u v heq hcell, hcell, SimpleGraph.dist_self]
      simp [hr]
  · rw [dist_eq_base_of_different_fibers hG u v hcell]

theorem ball_card_eq_sum {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r : ℕ) (hr : 1 ≤ r) :
    (ball (blowupGraph G Q) u r).card =
      ∑ c ∈ ball G u.1 r, Fintype.card (Q c) := by
  classical
  rw [ball_eq_sigma hG u r hr, Finset.card_sigma]
  simp

/-- Actual ball growth transfers with precisely the nonempty fiber and
uniform multiplicity constants, without any quasi-isometry assertion. -/
theorem ball_card_bounds {C : Type*} [Fintype C] {G : SimpleGraph C}
    {Q : C → Type*} [∀ c, Fintype (Q c)] [∀ c, Nonempty (Q c)]
    (hG : G.Connected) (u : Σ c, Q c) (r nu : ℕ) (hr : 1 ≤ r)
    (hnu : ∀ c, Fintype.card (Q c) ≤ nu) :
    (ball G u.1 r).card ≤ (ball (blowupGraph G Q) u r).card ∧
      (ball (blowupGraph G Q) u r).card ≤ nu * (ball G u.1 r).card := by
  rw [ball_card_eq_sum hG u r hr]
  exact ⟨fiber_sum_lower Q _, fiber_sum_upper Q _ nu hnu⟩

end FractionalDimension.CliqueBlowupSpheres

#print axioms FractionalDimension.CliqueBlowupSpheres.exists_lift_walk
#print axioms FractionalDimension.CliqueBlowupSpheres.blowup_connected
#print axioms FractionalDimension.CliqueBlowupSpheres.dist_eq_base_of_different_fibers
#print axioms FractionalDimension.CliqueBlowupSpheres.dist_eq_one_of_same_fiber
#print axioms FractionalDimension.CliqueBlowupSpheres.sphere_eq_sigma
#print axioms FractionalDimension.CliqueBlowupSpheres.sphere_one_card_eq
#print axioms FractionalDimension.CliqueBlowupSpheres.sphere_card_bounds
#print axioms FractionalDimension.CliqueBlowupSpheres.sphere_card_lower
#print axioms FractionalDimension.CliqueBlowupSpheres.sphere_one_card_upper

#print axioms FractionalDimension.CliqueBlowupSpheres.transfer_sphere_power_bounds

#print axioms FractionalDimension.CliqueBlowupSpheres.ball_eq_sigma
#print axioms FractionalDimension.CliqueBlowupSpheres.ball_card_bounds
