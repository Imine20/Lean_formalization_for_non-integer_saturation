import FractionalDimension.AssouadSeparatorProof

open scoped BigOperators

namespace FractionalDimension.CapacityWeak

/-- Averaging on the interval of shell indices from R+1 through 2R.
This statement uses only the finite shell labels, which may be capped. -/
private theorem exists_thin_shell {n : ℕ} (U : Finset (Fin n))
    (delta : Fin n → ℕ) (R : ℕ) (hR : 1 ≤ R) :
    ∃ r : ℕ, R < r ∧ r ≤ 2 * R ∧
      R * (U.filter (fun v => delta v = r)).card ≤
        (U.filter (fun v => delta v ≤ 2 * R)).card := by
  let W := U.filter (fun v => delta v ≤ 2 * R)
  let I := Finset.Ioc R (2 * R)
  have hI : I.Nonempty := Finset.nonempty_Ioc.mpr (by omega)
  have hIcard : I.card = R := by
    dsimp [I]
    rw [Nat.card_Ioc]
    omega
  obtain ⟨r, hr, hmin⟩ := I.exists_min_image
    (fun t => (W.filter (fun v => delta v = t)).card) hI
  obtain ⟨hrlo, hrhi⟩ := Finset.mem_Ioc.mp hr
  have hshell : W.filter (fun v => delta v = r) = U.filter (fun v => delta v = r) := by
    ext v
    simp only [W, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, _⟩, hvr⟩
      exact ⟨hv, hvr⟩
    · rintro ⟨hv, hvr⟩
      exact ⟨⟨hv, by omega⟩, hvr⟩
  refine ⟨r, hrlo, hrhi, ?_⟩
  change R * (U.filter (fun v => delta v = r)).card ≤ W.card
  rw [← hIcard, ← hshell]
  calc
    I.card * (W.filter (fun v => delta v = r)).card =
        ∑ _t ∈ I, (W.filter (fun v => delta v = r)).card := by simp
    _ ≤ ∑ t ∈ I, (W.filter (fun v => delta v = t)).card :=
      Finset.sum_le_sum (fun t ht => hmin t ht)
    _ ≤ W.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter W I delta]
      exact Finset.card_filter_le _ _

/-- Finite padded cut from a radius-R cover by centers with bounded overlap
at radius 2R. The only metric constraint is that radial labels change by at
most one across an edge. In particular, unreachable centers can use a cap
above 2R. No volume estimate or covering exponent is used. -/
theorem cut_of_bounded_overlap {n : ℕ}
    (G : SimpleGraph (Fin n)) (delta : Fin n → Fin n → ℕ)
    (U Z : Finset (Fin n)) (R : ℕ) (K : ℝ) (hR : 1 ≤ R)
    (hnet : ∀ v ∈ U, ∃ z ∈ Z, delta z v ≤ R)
    (hoverlap : ∀ v ∈ U, ((Z.filter (fun z => delta z v ≤ 2 * R)).card : ℝ) ≤ K)
    (hstep : ∀ z v w, G.Adj v w → delta z w ≤ delta z v + 1) :
    ∃ (J : Finset (Fin n)) (blocks : Fin n → Finset (Fin n)),
      J ⊆ U ∧ Z.biUnion blocks = U \ J ∧
      (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → Disjoint (blocks z) (blocks w)) ∧
      (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w →
        ∀ v ∈ blocks z, ∀ x ∈ blocks w, ¬ G.Adj v x) ∧
      (∀ z ∈ Z, ∀ v ∈ blocks z, delta z v ≤ 2 * R) ∧
      (R : ℝ) * (J.card : ℝ) ≤ K * (U.card : ℝ) := by
  classical
  have hchoices (z : Fin n) := exists_thin_shell U (delta z) R hR
  choose rho hrlo hrhi hthin using hchoices
  let J := Z.biUnion (fun z => U.filter (fun v => delta z v = rho z))
  let blocks (z : Fin n) :=
    (U \ J).filter (fun v =>
      delta z v < rho z ∧ ∀ w ∈ Z, w < z → ¬ delta w v < rho w)
  have hJsub : J ⊆ U := by
    intro v hv
    obtain ⟨z, _, hzv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hzv).1
  have hcardCut : J.card ≤ ∑ z ∈ Z, (U.filter (fun v => delta z v = rho z)).card :=
    Finset.card_biUnion_le
  have hcostNat :
      R * J.card ≤ ∑ z ∈ Z, (U.filter (fun v => delta z v ≤ 2 * R)).card := by
    calc
      R * J.card ≤ R * (∑ z ∈ Z, (U.filter (fun v => delta z v = rho z)).card) :=
        Nat.mul_le_mul_left R hcardCut
      _ = ∑ z ∈ Z, R * (U.filter (fun v => delta z v = rho z)).card := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun z _ => hthin z)
  have hcostReal :
      (R : ℝ) * (J.card : ℝ) ≤
        ∑ z ∈ Z, ((U.filter (fun v => delta z v ≤ 2 * R)).card : ℝ) := by
    exact_mod_cast hcostNat
  have hcost : (R : ℝ) * (J.card : ℝ) ≤ K * (U.card : ℝ) := by
    calc
      (R : ℝ) * (J.card : ℝ) ≤
          ∑ z ∈ Z, ((U.filter (fun v => delta z v ≤ 2 * R)).card : ℝ) := hcostReal
      _ = ∑ v ∈ U, ((Z.filter (fun z => delta z v ≤ 2 * R)).card : ℝ) := by
        exact_mod_cast AssouadSeparatorProof.sum_filtered_cards_comm Z U
          (fun z v => delta z v ≤ 2 * R)
      _ ≤ ∑ _v ∈ U, K := Finset.sum_le_sum (fun v hv => hoverlap v hv)
      _ = K * (U.card : ℝ) := by simp [mul_comm]
  have memBlock (z v : Fin n) :
      v ∈ blocks z ↔ v ∈ U \ J ∧ delta z v < rho z ∧
        ∀ w ∈ Z, w < z → ¬ delta w v < rho w := by
    simp only [blocks, Finset.mem_filter]
  have hcover : Z.biUnion blocks = U \ J := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨z, _, hzv⟩ := Finset.mem_biUnion.mp hv
      exact (memBlock z v).mp hzv |>.1
    · intro v hv
      obtain ⟨z, hz, hzv⟩ := hnet v (Finset.mem_sdiff.mp hv).1
      let candidates := Z.filter (fun w => delta w v < rho w)
      have hn : candidates.Nonempty :=
        ⟨z, Finset.mem_filter.mpr ⟨hz, lt_of_le_of_lt hzv (hrlo z)⟩⟩
      obtain ⟨w, hw, hmin⟩ := candidates.exists_min_image (fun w => w) hn
      obtain ⟨hwZ, hwv⟩ := Finset.mem_filter.mp hw
      apply Finset.mem_biUnion.mpr
      refine ⟨w, hwZ, (memBlock w v).mpr ⟨hv, hwv, ?_⟩⟩
      intro c hc hlt hcv
      have hcmem : c ∈ candidates := Finset.mem_filter.mpr ⟨hc, hcv⟩
      exact (not_lt_of_ge (hmin c hcmem)) hlt
  have hretained_ne {z v : Fin n} (hz : z ∈ Z) (hv : v ∈ U \ J) :
      delta z v ≠ rho z := by
    intro hEq
    apply (Finset.mem_sdiff.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hEq⟩⟩
  have hretained_same {z v w : Fin n} (hz : z ∈ Z)
      (hv : v ∈ U \ J) (hw : w ∈ U \ J) (ha : G.Adj v w) :
      delta z v < rho z ↔ delta z w < rho z := by
    have hvne := hretained_ne hz hv
    have hwne := hretained_ne hz hw
    have hforward := hstep z v w ha
    have hbackward := hstep z w v ha.symm
    omega
  refine ⟨J, blocks, hJsub, hcover, ?_, ?_, ?_, hcost⟩
  · intro z hz w hw hne
    apply Finset.disjoint_left.mpr
    intro v hv hwv
    have hv' := (memBlock z v).mp hv
    have hw' := (memBlock w v).mp hwv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hw'.2.2 z hz hlt) hv'.2.1
    · exact (hv'.2.2 w hw hgt) hw'.2.1
  · intro z hz w hw hne v hv x hx ha
    have hv' := (memBlock z v).mp hv
    have hx' := (memBlock w x).mp hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hx'.2.2 z hz hlt) ((hretained_same hz hv'.1 hx'.1 ha).mp hv'.2.1)
    · exact (hv'.2.2 w hw hgt) ((hretained_same hw hv'.1 hx'.1 ha).mpr hx'.2.1)
  · intro z _ v hv
    exact ((memBlock z v).mp hv).2.1.le.trans (hrhi z)

end FractionalDimension.CapacityWeak
