import FractionalDimension.ExternalInputs
import Mathlib.Data.Finset.Max

namespace FractionalDimension

/-- Small nonnegative integer weights with total at most `a` can be grouped
into two sides of weight at most `2*a/3`. No ordering of the blocks is assumed. -/
theorem balanced_weight_partition {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (w : ι → ℕ) (a : ℕ)
    (hsmall : ∀ i ∈ I, 3 * w i ≤ a)
    (htotal : ∑ i ∈ I, w i ≤ a) :
    ∃ J : Finset ι, J ⊆ I ∧
      3 * (∑ i ∈ J, w i) ≤ 2 * a ∧
      3 * (∑ i ∈ I \ J, w i) ≤ 2 * a := by
  classical
  let candidates := I.powerset.filter (fun J => 3 * (∑ i ∈ J, w i) ≤ 2 * a)
  have hempty : ∅ ∈ candidates := by simp [candidates]
  obtain ⟨J, hJ, hmax⟩ := candidates.exists_max_image (fun J => ∑ i ∈ J, w i) ⟨∅, hempty⟩
  have hJsub : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  have hJbound : 3 * (∑ i ∈ J, w i) ≤ 2 * a := (Finset.mem_filter.mp hJ).2
  refine ⟨J, hJsub, hJbound, ?_⟩
  by_contra hright
  have hpartition : (∑ i ∈ I \ J, w i) + (∑ i ∈ J, w i) = ∑ i ∈ I, w i := by
    rw [<- Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hJsub]
  have hleftsmall : 3 * (∑ i ∈ J, w i) < a := by omega
  have hpositive : ∃ i ∈ I \ J, 0 < w i := by
    by_contra hnone
    have hz : ∑ i ∈ I \ J, w i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : ¬ 0 < w i := by intro hp; exact hnone ⟨i, hi, hp⟩
      omega
    omega
  obtain ⟨i, hi, hwi⟩ := hpositive
  have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
  have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
  have hinsert : insert i J ∈ candidates := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      exact Finset.insert_subset hiI hJsub
    · rw [Finset.sum_insert hiJ]
      have := hsmall i hiI
      omega
  have hmaximal := hmax (insert i J) hinsert
  rw [Finset.sum_insert hiJ] at hmaximal
  omega

/-- Group separated small clusters into a balanced separator, retaining the
exact original cut. All adjacency is in the ambient graph. -/
theorem balanced_separator_of_small_blocks {ι : Type*} [DecidableEq ι] {N : ℕ}
    (G : SimpleGraph (Fin N)) (U cut : Finset (Fin N))
    (I : Finset ι) (blocks : ι → Finset (Fin N))
    (hcut : cut ⊆ U) (hcover : I.biUnion blocks = U \ cut)
    (hdis : (I : Set ι).PairwiseDisjoint blocks)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ v ∈ blocks i, ∀ w ∈ blocks j, ¬ G.Adj v w)
    (hsmall : ∀ i ∈ I, 3 * (blocks i).card ≤ U.card) :
    ∃ S : BalancedSeparator G U, S.cut = cut := by
  classical
  have htotal : ∑ i ∈ I, (blocks i).card ≤ U.card := by
    rw [<- Finset.card_biUnion hdis, hcover]
    exact Finset.card_le_card Finset.sdiff_subset
  obtain ⟨J, hJ, hleft, hright⟩ := balanced_weight_partition I (fun i => (blocks i).card)
    U.card hsmall htotal
  let left := J.biUnion blocks
  let right := (I \ J).biUnion blocks
  have hleftsubset : left ⊆ U \ cut := by
    intro v hv
    rw [<- hcover]
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, hJ hi, hv⟩
  have hrightsubset : right ⊆ U \ cut := by
    intro v hv
    rw [<- hcover]
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_sdiff.mp hi).1, hv⟩
  have hsidecover : left ∪ right = U \ cut := by
    rw [<- hcover]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, left, right]
    constructor
    · rintro (⟨i, hi, hv⟩ | ⟨i, ⟨hi, _⟩, hv⟩)
      · exact ⟨i, hJ hi, hv⟩
      · exact ⟨i, hi, hv⟩
    · rintro ⟨i, hi, hv⟩
      by_cases hij : i ∈ J
      · exact Or.inl ⟨i, hij, hv⟩
      · exact Or.inr ⟨i, ⟨hi, hij⟩, hv⟩
  have hdisL : (J : Set ι).PairwiseDisjoint blocks := fun i hi j hj hne => hdis (hJ hi) (hJ hj) hne
  have hdisR : ((I \ J : Finset ι) : Set ι).PairwiseDisjoint blocks := fun i hi j hj hne =>
    hdis (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1 hne
  refine ⟨{
    left := left
    cut := cut
    right := right
    partition := ?_
    left_cut := ?_
    left_right := ?_
    cut_right := ?_
    left_balanced := ?_
    right_balanced := ?_
    separated := ?_
  }, rfl⟩
  · calc
      left ∪ cut ∪ right = (left ∪ right) ∪ cut := by ac_rfl
      _ = (U \ cut) ∪ cut := by rw [hsidecover]
      _ = U := Finset.sdiff_union_of_subset hcut
  · apply Finset.disjoint_left.mpr
    intro v hv hc
    exact (Finset.mem_sdiff.mp (hleftsubset hv)).2 hc
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hw
    have hne : i ≠ j := by
      intro heq
      subst j
      exact (Finset.mem_sdiff.mp hj).2 hi
    exact Finset.disjoint_left.mp (hdis (hJ hi) (Finset.mem_sdiff.mp hj).1 hne) hvi hvj
  · apply Finset.disjoint_left.mpr
    intro v hc hv
    exact (Finset.mem_sdiff.mp (hrightsubset hv)).2 hc
  · simpa only [left, Finset.card_biUnion hdisL] using hleft
  · simpa only [right, Finset.card_biUnion hdisR] using hright
  · intro v hv w hw
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hw
    have hne : i ≠ j := by
      intro heq
      subst j
      exact (Finset.mem_sdiff.mp hj).2 hi
    exact hsep i (hJ hi) j (Finset.mem_sdiff.mp hj).1 hne v hvi w hwj

end FractionalDimension