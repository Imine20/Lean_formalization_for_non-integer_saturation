import FractionalDimension.Covering

/-! Finite balls and uniform packing for componentwise graph metrics. -/

namespace FractionalDimension.CapacityMetric

/-- Unreachable vertices have extended distance infinity. -/
noncomputable def ambientBall {N : ℕ} (G : SimpleGraph (Fin N))
    (x : Fin N) (R : ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => G.edist x v ≤ (R : ℕ∞))

@[simp] theorem mem_ambientBall {N : ℕ} {G : SimpleGraph (Fin N)}
    {x v : Fin N} {R : ℕ} :
    v ∈ ambientBall G x R ↔ G.edist x v ≤ (R : ℕ∞) := by
  classical
  simp [ambientBall]

theorem ambientBall_mono {N : ℕ} (G : SimpleGraph (Fin N))
    (x : Fin N) {R S : ℕ} (h : R ≤ S) :
    ambientBall G x R ⊆ ambientBall G x S := by
  intro v hv
  exact mem_ambientBall.mpr ((mem_ambientBall.mp hv).trans (by exact_mod_cast h))

theorem mem_ambientBall_succ_of_adj {N : ℕ} (G : SimpleGraph (Fin N))
    (x : Fin N) {v w : Fin N} {R : ℕ} (hv : v ∈ ambientBall G x R)
    (hvw : G.Adj v w) : w ∈ ambientBall G x (R + 1) := by
  apply mem_ambientBall.mpr
  have hd : G.edist v w = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hvw
  calc
    G.edist x w ≤ G.edist x v + G.edist v w := G.edist_triangle
    _ ≤ (R : ℕ∞) + 1 := by rw [hd]; exact add_le_add (mem_ambientBall.mp hv) le_rfl
    _ = ((R + 1 : ℕ) : ℕ∞) := by simp

/-- A real-radius graph ball uses the usual finite distance on one component. -/
def InBall {N : ℕ} (G : SimpleGraph (Fin N))
    (x v : Fin N) (R : ℝ) : Prop :=
  G.Reachable x v ∧ (G.dist x v : ℝ) ≤ R

theorem inBall_nat_iff {N : ℕ} {G : SimpleGraph (Fin N)}
    {x v : Fin N} {R : ℕ} : InBall G x v R ↔ v ∈ ambientBall G x R := by
  rw [mem_ambientBall]
  constructor
  · rintro ⟨hr, hd⟩
    rw [← hr.coe_dist_eq_edist]
    exact_mod_cast hd
  · intro hd
    have hr : G.Reachable x v := SimpleGraph.reachable_of_edist_ne_top (ne_of_lt
      (hd.trans_lt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top R))))
    refine ⟨hr, ?_⟩
    rw [← hr.coe_dist_eq_edist] at hd
    exact_mod_cast hd

/-- Finite intrinsic dimension supplies such a cover with one exponent and
one constant for all components and all graphs. -/
def UniformComponentCover (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (q : Fin (n m)) (r R : ℝ), 0 < r → r < R →
      ∃ Z : Finset (Fin (n m)),
        (∀ v, InBall (G m) q v R → ∃ z ∈ Z, InBall (G m) z v r) ∧
        (Z.card : ℝ) ≤ C * (R / r) ^ s

def Separated {N : ℕ} (G : SimpleGraph (Fin N))
    (Z : Finset (Fin N)) (R : ℕ) : Prop :=
  ∀ v ∈ Z, ∀ w ∈ Z, v ≠ w → (R : ℕ∞) < G.edist v w

theorem exists_separated_net {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (R : ℕ) :
    ∃ Z : Finset (Fin N), Z ⊆ U ∧ Separated G Z R ∧
      ∀ v ∈ U, ∃ z ∈ Z, v ∈ ambientBall G z R := by
  classical
  let candidates := U.powerset.filter (fun Z => Separated G Z R)
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), ?_⟩⟩
    intro v hv
    exact (Finset.notMem_empty v hv).elim
  obtain ⟨Z, hZ, hmax⟩ := candidates.exists_max_image Finset.card hnonempty
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
  have hsep : Separated G Z R := (Finset.mem_filter.mp hZ).2
  refine ⟨Z, hsub, hsep, ?_⟩
  intro v hv
  by_contra hnot
  simp only [mem_ambientBall, not_exists, not_and, not_le] at hnot
  have hvnot : v ∉ Z := by
    intro hvZ
    have h := hnot v hvZ
    simp at h
  have hins : Separated G (insert v Z) R := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxZ
    · rcases Finset.mem_insert.mp hy with rfl | hyZ
      · exact (hxy rfl).elim
      · simpa only [SimpleGraph.edist_comm] using hnot y hyZ
    · rcases Finset.mem_insert.mp hy with rfl | hyZ
      · exact hnot x hxZ
      · exact hsep x hxZ y hyZ hxy
  have hcandidate : insert v Z ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hsub), hins⟩
  have hcard := hmax (insert v Z) hcandidate
  simp [Finset.card_insert_of_notMem hvnot] at hcard

theorem uniform_net_overlap {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformComponentCover n G s) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (Z : Finset (Fin (n m))) (R : ℕ), 1 ≤ R →
      Separated (G m) Z R → ∀ q,
      (((Z ∩ ambientBall (G m) q (2 * R)).card : ℕ) : ℝ) ≤ K := by
  classical
  rcases h with ⟨C, hC, hcover⟩
  refine ⟨C * (6 : ℝ) ^ s, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) s), ?_⟩
  intro m Z R hR hsep q
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  obtain ⟨Y, hycover, hycard⟩ :=
    hcover m q ((R : ℝ) / 3) (2 * (R : ℝ)) (by linarith) (by linarith)
  let T := Z ∩ ambientBall (G m) q (2 * R)
  have hmap (v : Fin (n m)) (hv : v ∈ T) :
      ∃ y ∈ Y, InBall (G m) y v ((R : ℝ) / 3) := by
    apply hycover
    have hball := inBall_nat_iff.mpr (Finset.mem_inter.mp hv).2
    simpa only [InBall, Nat.cast_mul, Nat.cast_ofNat] using hball
  let f (v : Fin (n m)) := if hv : v ∈ T then Classical.choose (hmap v hv) else v
  have hf (v : Fin (n m)) (hv : v ∈ T) :
      f v ∈ Y ∧ InBall (G m) (f v) v ((R : ℝ) / 3) := by
    simp only [f, dite_eq_left hv]
    exact Classical.choose_spec (hmap v hv)
  have hcount : T.card ≤ Y.card := by
    apply Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1)
    intro v hv w hw heq
    by_contra hne
    have hfar := hsep v (Finset.mem_inter.mp hv).1 w (Finset.mem_inter.mp hw).1 hne
    obtain ⟨hvreach, hvbound⟩ := (hf v hv).2
    have hwball := (hf w hw).2
    rw [← heq] at hwball
    obtain ⟨hwreach, hwbound⟩ := hwball
    have hreach : (G m).Reachable v w := hvreach.symm.trans hwreach
    have htri : (G m).dist v w ≤ (G m).dist v (f v) + (G m).dist (f v) w :=
      hvreach.symm.dist_triangle_left w
    have hsum : ((G m).dist v w : ℝ) ≤ (R : ℝ) := by
      have hcast : ((G m).dist v w : ℝ) ≤
          ((G m).dist v (f v) : ℝ) + ((G m).dist (f v) w : ℝ) := by
        exact_mod_cast htri
      have hrev : (G m).dist v (f v) = (G m).dist (f v) v := SimpleGraph.dist_comm
      rw [hrev] at hcast
      linarith
    rw [← hreach.coe_dist_eq_edist] at hfar
    exact (not_lt_of_ge hsum) (by exact_mod_cast hfar)
  calc
    (T.card : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hcount
    _ ≤ C * (2 * (R : ℝ) / ((R : ℝ) / 3)) ^ s := hycard
    _ = C * (6 : ℝ) ^ s := by
      congr 2
      have hpos : (R : ℝ) ≠ 0 := by linarith
      field_simp; ring

/-- Finite radial labels for choosing a shell through scale 2R. -/
noncomputable def radialLabel {N : ℕ} (G : SimpleGraph (Fin N))
    (R : ℕ) (z v : Fin N) : ℕ := by
  classical
  exact if G.Reachable z v then G.dist z v else 2 * R + 1

theorem radialLabel_le_iff {N : ℕ} {G : SimpleGraph (Fin N)} {R t : ℕ}
    (ht : t ≤ 2 * R) (z v : Fin N) :
    radialLabel G R z v ≤ t ↔ v ∈ ambientBall G z t := by
  classical
  rw [← inBall_nat_iff]
  unfold radialLabel InBall
  by_cases hr : G.Reachable z v
  · simp [hr, Nat.cast_le]
  · simp [hr]
    omega

theorem radialLabel_step {N : ℕ} (G : SimpleGraph (Fin N)) (R : ℕ)
    (z v w : Fin N) (hvw : G.Adj v w) :
    radialLabel G R z w ≤ radialLabel G R z v + 1 := by
  classical
  by_cases hr : G.Reachable z v
  · have hdist : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvw
    simpa [radialLabel, hr, hr.trans hvw.reachable, hdist] using hvw.reachable.dist_triangle_right z
  · have hn : ¬ G.Reachable z w := fun h => hr (h.trans hvw.symm.reachable)
    simp [radialLabel, hr, hn]

end FractionalDimension.CapacityMetric
