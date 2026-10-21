import FractionalDimension.ExternalInputs
import FractionalDimension.ClusterGrouping
import FractionalDimension.SeparatorScale

/-!
# Finite geometric ingredients for the Assouad separator theorem

These are proved from the actual graph metric and the existing UniformCover
predicate. No separator existence hypothesis is introduced. The full theorem
below follows from maximal nets, finite shell averaging, grouping and scale selection.
-/

open scoped BigOperators

namespace FractionalDimension.AssouadSeparatorProof

noncomputable def ball {N : ℕ} (G : SimpleGraph (Fin N))
    (q : Fin N) (R : ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => G.dist q v ≤ R)

noncomputable def sphereIn {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) : Finset (Fin N) := by
  classical
  exact U.filter (fun v => G.dist q v = r)

noncomputable def insideIn {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) : Finset (Fin N) := by
  classical
  exact U.filter (fun v => G.dist q v < r)

noncomputable def outsideIn {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) : Finset (Fin N) := by
  classical
  exact U.filter (fun v => r < G.dist q v)

@[simp] theorem mem_ball {N : ℕ} (G : SimpleGraph (Fin N))
    (q v : Fin N) (R : ℕ) : v ∈ ball G q R ↔ G.dist q v ≤ R := by
  classical
  simp [ball]

@[simp] theorem mem_sphereIn {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q v : Fin N) (r : ℕ) :
    v ∈ sphereIn G U q r ↔ v ∈ U ∧ G.dist q v = r := by
  classical
  simp [sphereIn]

@[simp] theorem mem_insideIn {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q v : Fin N) (r : ℕ) :
    v ∈ insideIn G U q r ↔ v ∈ U ∧ G.dist q v < r := by
  classical
  simp [insideIn]

@[simp] theorem mem_outsideIn {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q v : Fin N) (r : ℕ) :
    v ∈ outsideIn G U q r ↔ v ∈ U ∧ r < G.dist q v := by
  classical
  simp [outsideIn]

/-- The exact integer sphere separates the strict inner and outer sets. -/
theorem radial_no_edges {N : ℕ} {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) (U : Finset (Fin N)) (q : Fin N) (r : ℕ)
    (v : Fin N) (hv : v ∈ insideIn G U q r)
    (w : Fin N) (hw : w ∈ outsideIn G U q r) : ¬ G.Adj v w := by
  intro hadj
  have hvdist := (mem_insideIn G U q v r).mp hv |>.2
  have hwdist := (mem_outsideIn G U q w r).mp hw |>.2
  have htri : G.dist q w ≤ G.dist q v + G.dist v w := hconn.dist_triangle
  have hadjdist : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  omega

theorem radial_partition {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) :
    insideIn G U q r ∪ sphereIn G U q r ∪ outsideIn G U q r = U := by
  classical
  ext v
  by_cases hv : v ∈ U
  · simp [hv]
    omega
  · simp [hv]

theorem radial_inside_sphere_disjoint {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) :
    Disjoint (insideIn G U q r) (sphereIn G U q r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hs
  have hlt := (mem_insideIn G U q v r).mp hv |>.2
  have heq := (mem_sphereIn G U q v r).mp hs |>.2
  omega

theorem radial_inside_outside_disjoint {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) :
    Disjoint (insideIn G U q r) (outsideIn G U q r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have hlt := (mem_insideIn G U q v r).mp hv |>.2
  have hgt := (mem_outsideIn G U q v r).mp hw |>.2
  omega

theorem radial_sphere_outside_disjoint {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (r : ℕ) :
    Disjoint (sphereIn G U q r) (outsideIn G U q r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have heq := (mem_sphereIn G U q v r).mp hv |>.2
  have hgt := (mem_outsideIn G U q v r).mp hw |>.2
  omega

/-- A vertex belongs to at most one integer sphere, even inside an arbitrary U. -/
theorem sum_sphere_cards_le {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (I : Finset ℕ) :
    ∑ r ∈ I, (sphereIn G U q r).card ≤ U.card := by
  classical
  have hfiber := Finset.sum_card_fiberwise_eq_card_filter U I (fun v => G.dist q v)
  change (∑ r ∈ I, (U.filter (fun v => G.dist q v = r)).card) ≤ U.card
  rw [hfiber]
  exact Finset.card_filter_le _ _

/-- Finite shell averaging, with no probability or measure-theory assumption. -/
theorem exists_thin_sphere {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (I : Finset ℕ) (hI : I.Nonempty) :
    ∃ r ∈ I, I.card * (sphereIn G U q r).card ≤ U.card := by
  classical
  obtain ⟨r, hr, hmin⟩ := I.exists_min_image (fun t => (sphereIn G U q t).card) hI
  refine ⟨r, hr, ?_⟩
  calc
    I.card * (sphereIn G U q r).card =
        ∑ _t ∈ I, (sphereIn G U q r).card := by simp
    _ ≤ ∑ t ∈ I, (sphereIn G U q t).card :=
      Finset.sum_le_sum (fun t ht => hmin t ht)
    _ ≤ U.card := sum_sphere_cards_le G U q I

/-- All-scale covering implies uniform polynomial bounds on actual graph balls. -/
theorem uniform_ball_card_bound {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ D : ℝ, 0 < D ∧ ∀ m q (R : ℕ), 1 ≤ R →
      ((ball (G m) q R).card : ℝ) ≤ D * (R : ℝ) ^ s := by
  classical
  rcases h with ⟨hconn, C, hC, hcover⟩
  refine ⟨C * (3 : ℝ) ^ s, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) s), ?_⟩
  intro m q R hR
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  obtain ⟨Z, hZ, hcard⟩ := hcover m q (1 / 3) (R : ℝ) (by norm_num) (by linarith)
  have hsubset : ball (G m) q R ⊆ Z := by
    intro v hv
    have hvball : ((G m).dist q v : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast (mem_ball (G m) q v R).mp hv
    obtain ⟨z, hz, hzv⟩ := hZ v hvball
    have hdistlt : (G m).dist z v < 1 := by
      exact_mod_cast (show ((G m).dist z v : ℝ) < 1 by linarith)
    have hzero : (G m).dist z v = 0 := by omega
    have hzeq : z = v := (hconn m).dist_eq_zero_iff.mp hzero
    simpa [hzeq] using hz
  have hcards : ((ball (G m) q R).card : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  calc
    ((ball (G m) q R).card : ℝ) ≤ (Z.card : ℝ) := hcards
    _ ≤ C * ((R : ℝ) / (1 / 3)) ^ s := hcard
    _ = (C * (3 : ℝ) ^ s) * (R : ℝ) ^ s := by
      rw [show (R : ℝ) / (1 / 3) = 3 * (R : ℝ) by ring]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg R)]
      ring

/-- Strict separation in the actual ambient unit-edge graph metric. -/
def Separated {N : ℕ} (G : SimpleGraph (Fin N))
    (Z : Finset (Fin N)) (R : ℕ) : Prop :=
  ∀ v ∈ Z, ∀ w ∈ Z, v ≠ w → R < G.dist v w

/-- A maximal finite separated subset covers the original set at radius R. -/
theorem exists_separated_net {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (R : ℕ) :
    ∃ Z : Finset (Fin N), Z ⊆ U ∧ Separated G Z R ∧
      ∀ v ∈ U, ∃ z ∈ Z, G.dist z v ≤ R := by
  classical
  let candidates := U.powerset.filter (fun Z => Separated G Z R)
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), ?_⟩
    intro v hv
    exact (Finset.notMem_empty v hv).elim
  obtain ⟨Z, hZ, hmax⟩ := candidates.exists_max_image Finset.card hnonempty
  have hsub : Z ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
  have hsep : Separated G Z R := (Finset.mem_filter.mp hZ).2
  refine ⟨Z, hsub, hsep, ?_⟩
  intro v hv
  by_contra hnot
  push_neg at hnot
  have hvnot : v ∉ Z := by
    intro hvZ
    have h := hnot v hvZ
    simp [SimpleGraph.dist_self] at h
  have hins : Separated G (insert v Z) R := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxv | hxZ
    · subst x
      rcases Finset.mem_insert.mp hy with hyv | hyZ
      · subst y
        exact (hxy rfl).elim
      · simpa only [SimpleGraph.dist_comm] using hnot y hyZ
    · rcases Finset.mem_insert.mp hy with hyv | hyZ
      · subst y
        exact hnot x hxZ
      · exact hsep x hxZ y hyZ hxy
  have hcandidate : insert v Z ∈ candidates := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hsub), hins⟩
  have hcard := hmax (insert v Z) hcandidate
  simp [Finset.card_insert_of_notMem hvnot] at hcard

/-- A cover by balls of diameter at most R contains at most one R-separated
point in each covering ball, giving a true finite cardinal bound. -/
theorem separated_card_le_cover {N : ℕ} {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) (Z Y : Finset (Fin N)) (R : ℕ) (r : ℝ)
    (hsep : Separated G Z R)
    (hcover : ∀ v ∈ Z, ∃ y ∈ Y, (G.dist y v : ℝ) ≤ r)
    (hsmall : 2 * r ≤ (R : ℝ)) : Z.card ≤ Y.card := by
  classical
  let f (v : Fin N) : Fin N :=
    if hv : v ∈ Z then Classical.choose (hcover v hv) else v
  have hfmem (v : Fin N) (hv : v ∈ Z) : f v ∈ Y := by
    simp only [f, dif_pos hv]
    exact (Classical.choose_spec (hcover v hv)).1
  have hfdist (v : Fin N) (hv : v ∈ Z) : (G.dist (f v) v : ℝ) ≤ r := by
    simp only [f, dif_pos hv]
    exact (Classical.choose_spec (hcover v hv)).2
  apply Finset.card_le_card_of_injOn f (fun v hv => hfmem v hv)
  intro v hv w hw heq
  by_contra hne
  have hsepdist : (R : ℝ) < (G.dist v w : ℝ) := by
    exact_mod_cast hsep v hv w hw hne
  have htri : (G.dist v w : ℝ) ≤
      (G.dist v (f v) : ℝ) + (G.dist (f v) w : ℝ) := by
    exact_mod_cast (show G.dist v w ≤ G.dist v (f v) + G.dist (f v) w
      from hconn.dist_triangle)
  have hvdist : (G.dist v (f v) : ℝ) ≤ r := by
    simpa only [SimpleGraph.dist_comm] using hfdist v hv
  have hwdist : (G.dist (f v) w : ℝ) ≤ r := by
    rw [heq]
    exact hfdist w hw
  linarith

/-- The number of separated centers within radius 2R is uniformly bounded;
the bound depends on the cover constant and exponent, not the block size. -/
theorem uniform_net_overlap_bound {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (Z : Finset (Fin (n m))) (R : ℕ), 1 ≤ R →
      Separated (G m) Z R → ∀ q,
      ((Z.filter (fun z => (G m).dist q z ≤ 2 * R)).card : ℝ) ≤ K := by
  classical
  rcases h with ⟨hconn, C, hC, hcover⟩
  refine ⟨C * (6 : ℝ) ^ s, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) s), ?_⟩
  intro m Z R hR hsep q
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  obtain ⟨Y, hY, hcard⟩ :=
    hcover m q ((R : ℝ) / 3) (2 * (R : ℝ)) (by linarith) (by linarith)
  have hsep' : Separated (G m) (Z.filter (fun z => (G m).dist q z ≤ 2 * R)) R := by
    intro v hv w hw hne
    exact hsep v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne
  have hcover' : ∀ v ∈ Z.filter (fun z => (G m).dist q z ≤ 2 * R),
      ∃ y ∈ Y, ((G m).dist y v : ℝ) ≤ (R : ℝ) / 3 := by
    intro v hv
    apply hY
    exact_mod_cast (Finset.mem_filter.mp hv).2
  have hnat := separated_card_le_cover (hconn m)
    (Z.filter (fun z => (G m).dist q z ≤ 2 * R)) Y R ((R : ℝ) / 3)
    hsep' hcover' (by linarith)
  have hreal : ((Z.filter (fun z => (G m).dist q z ≤ 2 * R)).card : ℝ) ≤ (Y.card : ℝ) := by
    exact_mod_cast hnat
  calc
    ((Z.filter (fun z => (G m).dist q z ≤ 2 * R)).card : ℝ) ≤ (Y.card : ℝ) := hreal
    _ ≤ C * (2 * (R : ℝ) / ((R : ℝ) / 3)) ^ s := hcard
    _ = C * (6 : ℝ) ^ s := by
      have hRne : (R : ℝ) ≠ 0 := by linarith
      congr 2
      field_simp
      ring

/-- Finite double counting of arbitrary incidences. -/
theorem sum_filtered_cards_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (U : Finset β) (P : α → β → Prop) [DecidableRel P] :
    ∑ z ∈ Z, (U.filter (P z)).card = ∑ v ∈ U, (Z.filter (fun z => P z v)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Pick a thin exact sphere at one of the R integer radii in (R,2R]. -/
theorem exists_thin_sphere_between {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (q : Fin N) (R : ℕ) (hR : 1 ≤ R) :
    ∃ r : ℕ, R < r ∧ r ≤ 2 * R ∧
      R * (sphereIn G U q r).card ≤ (U ∩ ball G q (2 * R)).card := by
  classical
  have hI : (Finset.Ioc R (2 * R)).Nonempty :=
    Finset.nonempty_Ioc.mpr (by omega)
  obtain ⟨r, hr, hthin⟩ :=
    exists_thin_sphere G (U ∩ ball G q (2 * R)) q (Finset.Ioc R (2 * R)) hI
  have hrange := Finset.mem_Ioc.mp hr
  have hcardI : (Finset.Ioc R (2 * R)).card = R := by
    rw [Nat.card_Ioc]
    omega
  have hsphere : sphereIn G (U ∩ ball G q (2 * R)) q r = sphereIn G U q r := by
    ext v
    simp only [mem_sphereIn, Finset.mem_inter, mem_ball]
    constructor
    · rintro ⟨⟨hU, _⟩, heq⟩
      exact ⟨hU, heq⟩
    · rintro ⟨hU, heq⟩
      exact ⟨⟨hU, by omega⟩, heq⟩
  exact ⟨r, hrange.1, hrange.2, by simpa only [hcardI, hsphere] using hthin⟩

/-- Bounded pointwise overlap bounds the sum of masses of all net balls. -/
theorem sum_local_ball_cards_le {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (R : ℕ) (K : ℝ)
    (hK : ∀ v ∈ U, ((Z.filter (fun z => G.dist z v ≤ 2 * R)).card : ℝ) ≤ K) :
    (∑ z ∈ Z, ((U ∩ ball G z (2 * R)).card : ℝ)) ≤ K * (U.card : ℝ) := by
  classical
  have hfilter (z : Fin N) : U ∩ ball G z (2 * R) =
      U.filter (fun v => G.dist z v ≤ 2 * R) := by
    ext v
    simp
  calc
    (∑ z ∈ Z, ((U ∩ ball G z (2 * R)).card : ℝ)) =
        ∑ v ∈ U, ((Z.filter (fun z => G.dist z v ≤ 2 * R)).card : ℝ) := by
      simp_rw [hfilter]
      exact_mod_cast sum_filtered_cards_comm Z U (fun z v => G.dist z v ≤ 2 * R)
    _ ≤ ∑ _v ∈ U, K := Finset.sum_le_sum (fun v hv => hK v hv)
    _ = K * (U.card : ℝ) := by simp [mul_comm]

noncomputable def sphereCut {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) : Finset (Fin N) := by
  classical
  exact Z.biUnion (fun z => sphereIn G U z (rho z))

theorem sphereCut_subset {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) : sphereCut G U Z rho ⊆ U := by
  classical
  intro v hv
  obtain ⟨z, _, hsphere⟩ := Finset.mem_biUnion.mp hv
  exact (mem_sphereIn G U z v (rho z)).mp hsphere |>.1

/-- Every R-separated net admits simultaneous exact sphere cuts with total
cost at most K*|U|/R. The selection uses only finite shell averaging. -/
theorem exists_low_cost_sphere_cut {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ K : ℝ, 0 < K ∧ ∀ m (U Z : Finset (Fin (n m))) (R : ℕ),
      1 ≤ R → Separated (G m) Z R →
      ∃ rho : Fin (n m) → ℕ,
        (∀ z ∈ Z, R < rho z ∧ rho z ≤ 2 * R) ∧
        (R : ℝ) * ((sphereCut (G m) U Z rho).card : ℝ) ≤ K * (U.card : ℝ) := by
  classical
  obtain ⟨K, hK, hoverlap⟩ := uniform_net_overlap_bound h
  refine ⟨K, hK, ?_⟩
  intro m U Z R hR hsep
  have hchoices := fun q : Fin (n m) => exists_thin_sphere_between (G m) U q R hR
  choose rho hrlo hrhi hthin using hchoices
  refine ⟨rho, fun z _ => ⟨hrlo z, hrhi z⟩, ?_⟩
  have hcutcard : (sphereCut (G m) U Z rho).card ≤
      ∑ z ∈ Z, (sphereIn (G m) U z (rho z)).card := Finset.card_biUnion_le
  have hnat : R * (sphereCut (G m) U Z rho).card ≤
      ∑ z ∈ Z, (U ∩ ball (G m) z (2 * R)).card := by
    calc
      R * (sphereCut (G m) U Z rho).card ≤
          R * (∑ z ∈ Z, (sphereIn (G m) U z (rho z)).card) :=
        Nat.mul_le_mul_left R hcutcard
      _ = ∑ z ∈ Z, R * (sphereIn (G m) U z (rho z)).card := by rw [Finset.mul_sum]
      _ ≤ ∑ z ∈ Z, (U ∩ ball (G m) z (2 * R)).card :=
        Finset.sum_le_sum (fun z _ => hthin z)
  have hreal : (R : ℝ) * ((sphereCut (G m) U Z rho).card : ℝ) ≤
      ∑ z ∈ Z, ((U ∩ ball (G m) z (2 * R)).card : ℝ) := by
    exact_mod_cast hnat
  apply hreal.trans
  apply sum_local_ball_cards_le
  intro v _
  simpa only [SimpleGraph.dist_comm] using hoverlap m Z R hR hsep v

/-- Adjacent vertices surviving all exact sphere cuts have the same strict
membership in every selected ball. -/
theorem retained_same_membership {N : ℕ} {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) (U Z : Finset (Fin N)) (rho : Fin N → ℕ)
    (v : Fin N) (hv : v ∈ U \ sphereCut G U Z rho)
    (w : Fin N) (hw : w ∈ U \ sphereCut G U Z rho)
    (hadj : G.Adj v w) (z : Fin N) (hz : z ∈ Z) :
    G.dist z v < rho z ↔ G.dist z w < rho z := by
  classical
  obtain ⟨hvU, hvcut⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hwU, hwcut⟩ := Finset.mem_sdiff.mp hw
  have hvne : G.dist z v ≠ rho z := by
    intro heq
    apply hvcut
    apply Finset.mem_biUnion.mpr
    exact ⟨z, hz, (mem_sphereIn G U z v (rho z)).mpr ⟨hvU, heq⟩⟩
  have hwne : G.dist z w ≠ rho z := by
    intro heq
    apply hwcut
    apply Finset.mem_biUnion.mpr
    exact ⟨z, hz, (mem_sphereIn G U z w (rho z)).mpr ⟨hwU, heq⟩⟩
  have htri1 : G.dist z w ≤ G.dist z v + 1 := by
    have htri : G.dist z w ≤ G.dist z v + G.dist v w := hconn.dist_triangle
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using htri
  have htri2 : G.dist z v ≤ G.dist z w + 1 := by
    have htri : G.dist z v ≤ G.dist z w + G.dist w v := hconn.dist_triangle
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] using htri
  omega

/-- Assign each retained vertex to the first selected strict ball containing it. -/
noncomputable def firstCluster {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) (z : Fin N) : Finset (Fin N) := by
  classical
  exact (U \ sphereCut G U Z rho).filter (fun v => G.dist z v < rho z ∧
    ∀ w ∈ Z, w < z → ¬ G.dist w v < rho w)

@[simp] theorem mem_firstCluster {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) (z v : Fin N) :
    v ∈ firstCluster G U Z rho z ↔
      v ∈ U \ sphereCut G U Z rho ∧ G.dist z v < rho z ∧
        ∀ w ∈ Z, w < z → ¬ G.dist w v < rho w := by
  classical
  simp only [firstCluster, Finset.mem_filter]

theorem firstCluster_subset_retained {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) (z : Fin N) :
    firstCluster G U Z rho z ⊆ U \ sphereCut G U Z rho := by
  intro v hv
  exact (mem_firstCluster G U Z rho z v).mp hv |>.1

theorem firstCluster_subset_ball {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) (z : Fin N) (R : ℕ)
    (hr : rho z ≤ 2 * R) : firstCluster G U Z rho z ⊆ ball G z (2 * R) := by
  intro v hv
  apply (mem_ball G z v (2 * R)).mpr
  have hdist := (mem_firstCluster G U Z rho z v).mp hv |>.2.1
  omega

/-- First-center assignment gives disjoint blocks without any component oracle. -/
theorem firstClusters_disjoint {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ)
    (z : Fin N) (hz : z ∈ Z) (w : Fin N) (hw : w ∈ Z) (hne : z ≠ w) :
    Disjoint (firstCluster G U Z rho z) (firstCluster G U Z rho w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hwv
  have hv' := (mem_firstCluster G U Z rho z v).mp hv
  have hw' := (mem_firstCluster G U Z rho w v).mp hwv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hw'.2.2 z hz hlt) hv'.2.1
  · exact (hv'.2.2 w hw hgt) hw'.2.1

/-- Different first-center blocks have no ambient graph edges between them. -/
theorem firstClusters_no_edges {N : ℕ} {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) (U Z : Finset (Fin N)) (rho : Fin N → ℕ)
    (z : Fin N) (hz : z ∈ Z) (w : Fin N) (hw : w ∈ Z) (hne : z ≠ w)
    (v : Fin N) (hv : v ∈ firstCluster G U Z rho z)
    (x : Fin N) (hx : x ∈ firstCluster G U Z rho w) : ¬ G.Adj v x := by
  intro hadj
  have hv' := (mem_firstCluster G U Z rho z v).mp hv
  have hx' := (mem_firstCluster G U Z rho w x).mp hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsame := retained_same_membership hconn U Z rho v hv'.1 x hx'.1 hadj z hz
    exact (hx'.2.2 z hz hlt) (hsame.mp hv'.2.1)
  · have hsame := retained_same_membership hconn U Z rho v hv'.1 x hx'.1 hadj w hw
    exact (hv'.2.2 w hw hgt) (hsame.mpr hx'.2.1)

/-- Net coverage and radii strictly larger than R cover every retained vertex. -/
theorem firstClusters_union {N : ℕ} (G : SimpleGraph (Fin N))
    (U Z : Finset (Fin N)) (rho : Fin N → ℕ) (R : ℕ)
    (hnet : ∀ v ∈ U, ∃ z ∈ Z, G.dist z v ≤ R)
    (hr : ∀ z ∈ Z, R < rho z) :
    Z.biUnion (fun z => firstCluster G U Z rho z) = U \ sphereCut G U Z rho := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨z, _, hvz⟩ := Finset.mem_biUnion.mp hv
    exact firstCluster_subset_retained G U Z rho z hvz
  · intro v hv
    obtain ⟨z, hz, hzdist⟩ := hnet v (Finset.mem_sdiff.mp hv).1
    let candidates := Z.filter (fun w => G.dist w v < rho w)
    have hnonempty : candidates.Nonempty :=
      ⟨z, Finset.mem_filter.mpr ⟨hz, lt_of_le_of_lt hzdist (hr z hz)⟩⟩
    obtain ⟨w, hw, hmin⟩ := candidates.exists_min_image (fun w => w) hnonempty
    have hwZ : w ∈ Z := (Finset.mem_filter.mp hw).1
    have hwdist : G.dist w v < rho w := (Finset.mem_filter.mp hw).2
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hwZ, (mem_firstCluster G U Z rho w v).mpr ⟨hv, hwdist, ?_⟩⟩
    intro x hx hxw hxdist
    have hxcand : x ∈ candidates := Finset.mem_filter.mpr ⟨hx, hxdist⟩
    exact (not_lt_of_ge (hmin x hxcand)) hxw

/-- Uniform covers give genuine separated small-block decompositions after
cutting at most K*|U|/R vertices. The coefficient D is uniform as well. -/
theorem uniform_cluster_cut_data {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
      ∀ m (U : Finset (Fin (n m))) (R : ℕ), 1 ≤ R →
      ∃ (cut Z : Finset (Fin (n m))) (blocks : Fin (n m) → Finset (Fin (n m))),
        cut ⊆ U ∧ Z.biUnion blocks = U \ cut ∧
        (Z : Set (Fin (n m))).Pairwise (fun z w => Disjoint (blocks z) (blocks w)) ∧
        (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w →
          ∀ v ∈ blocks z, ∀ x ∈ blocks w, ¬ (G m).Adj v x) ∧
        (∀ z ∈ Z, ((blocks z).card : ℝ) ≤ D * (2 * (R : ℝ)) ^ s) ∧
        (R : ℝ) * (cut.card : ℝ) ≤ K * (U.card : ℝ) := by
  classical
  obtain ⟨D, hD, hball⟩ := uniform_ball_card_bound h
  obtain ⟨K, hK, hcut⟩ := exists_low_cost_sphere_cut h
  refine ⟨D, K, hD, hK, ?_⟩
  intro m U R hR
  obtain ⟨Z, _, hsep, hnet⟩ := exists_separated_net (G m) U R
  obtain ⟨rho, hrange, hcost⟩ := hcut m U Z R hR hsep
  refine ⟨sphereCut (G m) U Z rho, Z, firstCluster (G m) U Z rho,
    sphereCut_subset (G m) U Z rho, ?_, ?_, ?_, ?_, hcost⟩
  · exact firstClusters_union (G m) U Z rho R hnet (fun z hz => (hrange z hz).1)
  · intro z hz w hw hne
    exact firstClusters_disjoint (G m) U Z rho z hz w hw hne
  · intro z hz w hw hne v hv x hx
    exact firstClusters_no_edges (h.1 m) U Z rho z hz w hw hne v hv x hx
  · intro z hz
    have hsubset := firstCluster_subset_ball (G m) U Z rho z R (hrange z hz).2
    have hcard : ((firstCluster (G m) U Z rho z).card : ℝ) ≤
        ((ball (G m) z (2 * R)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    exact hcard.trans (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hball m z (2 * R) (by omega)))

/-- The whole vertex set is always a separator, for the bounded small-size case. -/
def allCutSeparator {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) : BalancedSeparator G U where
  left := ∅
  cut := U
  right := ∅
  partition := by simp
  left_cut := by simp
  left_right := by simp
  cut_right := by simp
  left_balanced := by simp
  right_balanced := by simp
  separated := by simp

@[simp] theorem allCutSeparator_cut {N : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) : (allCutSeparator G U).cut = U := rfl

/-- The entire geometric separator construction at an integer scale whose
ball mass is at most one third of the induced vertex set. -/
theorem uniform_balanced_separator_at_scale {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
      ∀ m (U : Finset (Fin (n m))) (R : ℕ), 1 ≤ R →
      3 * D * (2 * (R : ℝ)) ^ s ≤ (U.card : ℝ) →
      ∃ S : BalancedSeparator (G m) U,
        (R : ℝ) * (S.cut.card : ℝ) ≤ K * (U.card : ℝ) := by
  classical
  obtain ⟨D, K, hD, hK, hdata⟩ := uniform_cluster_cut_data h
  refine ⟨D, K, hD, hK, ?_⟩
  intro m U R hR hscale
  obtain ⟨cut, Z, blocks, hcut, hcover, hdis, hsep, hblocks, hcost⟩ := hdata m U R hR
  have hsmall : ∀ z ∈ Z, 3 * (blocks z).card ≤ U.card := by
    intro z hz
    have hreal : 3 * ((blocks z).card : ℝ) ≤ (U.card : ℝ) := by
      nlinarith [hblocks z hz]
    exact_mod_cast hreal
  obtain ⟨S, hScut⟩ := balanced_separator_of_small_blocks
    (G m) U cut Z blocks hcut hcover hdis hsep hsmall
  exact ⟨S, by simpa only [hScut] using hcost⟩

/-- The full previously external Assouad-to-hereditary-separator interface.
There are no geometric or separator hypotheses beyond the original UniformCover. -/
theorem assouad_separator_input_proof : AssouadSeparatorInput := by
  intro n G s hs hcover
  obtain ⟨D, K, hD, hK, hseparator⟩ := uniform_balanced_separator_at_scale hcover
  obtain ⟨B, hB, hscale⟩ := separator_scale_exists s D K hs hD hK
  refine ⟨B, hB, ?_⟩
  intro m U
  rcases hscale U.card with hsmall | ⟨R, hR, hmass, hbudget⟩
  · refine ⟨allCutSeparator (G m) U, ?_⟩
    exact hsmall
  · obtain ⟨S, hcost⟩ := hseparator m U R hR hmass
    refine ⟨S, le_trans ?_ hbudget⟩
    have hRpos : (0 : ℝ) < (R : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
    apply (le_div_iff₀ hRpos).2
    nlinarith [hcost]

end FractionalDimension.AssouadSeparatorProof

#print axioms FractionalDimension.AssouadSeparatorProof.radial_no_edges
#print axioms FractionalDimension.AssouadSeparatorProof.exists_thin_sphere
#print axioms FractionalDimension.AssouadSeparatorProof.uniform_ball_card_bound

#print axioms FractionalDimension.AssouadSeparatorProof.exists_separated_net
#print axioms FractionalDimension.AssouadSeparatorProof.separated_card_le_cover
#print axioms FractionalDimension.AssouadSeparatorProof.uniform_net_overlap_bound
#print axioms FractionalDimension.AssouadSeparatorProof.sum_filtered_cards_comm

#print axioms FractionalDimension.AssouadSeparatorProof.exists_thin_sphere_between
#print axioms FractionalDimension.AssouadSeparatorProof.exists_low_cost_sphere_cut
#print axioms FractionalDimension.AssouadSeparatorProof.retained_same_membership

#print axioms FractionalDimension.AssouadSeparatorProof.firstClusters_disjoint
#print axioms FractionalDimension.AssouadSeparatorProof.firstClusters_no_edges
#print axioms FractionalDimension.AssouadSeparatorProof.firstClusters_union
#print axioms FractionalDimension.AssouadSeparatorProof.uniform_cluster_cut_data

#print axioms FractionalDimension.AssouadSeparatorProof.allCutSeparator

#print axioms FractionalDimension.AssouadSeparatorProof.uniform_balanced_separator_at_scale

#check FractionalDimension.AssouadSeparatorProof.assouad_separator_input_proof
#print axioms FractionalDimension.AssouadSeparatorProof.assouad_separator_input_proof
