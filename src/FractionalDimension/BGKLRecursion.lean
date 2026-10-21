import FractionalDimension.Correctability
import FractionalDimension.ExternalInputs

/-!
# Cumulative-boundary separator recursion

This module proves the combinatorial/code portion of the degree-independent
distance bound. The scalar contraction condition is a reusable elementary
inequality, discharged by ScalarBudgets in the final BGKL theorem.
-/

namespace FractionalDimension

namespace BalancedSeparator

variable {N : ℕ} {G : SimpleGraph (Fin N)} {U : Finset (Fin N)}

theorem left_subset (S : BalancedSeparator G U) : S.left ⊆ U := by
  intro q hq
  rw [← S.partition]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)

theorem right_subset (S : BalancedSeparator G U) : S.right ⊆ U := by
  intro q hq
  rw [← S.partition]
  exact Finset.mem_union_right _ hq

theorem cut_subset (S : BalancedSeparator G U) : S.cut ⊆ U := by
  intro q hq
  rw [← S.partition]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)

theorem left_boundary {T : Finset (Fin N)} (S : BalancedSeparator G U)
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → G.Adj q r → r ∈ T) :
    ∀ q ∈ S.left, ∀ r, r ∉ S.left → G.Adj q r → r ∈ T ∪ S.cut := by
  intro q hq r hr hqr
  by_cases hrU : r ∈ U
  · have hrpart : r ∈ S.left ∪ S.cut ∪ S.right := by rwa [S.partition]
    rcases Finset.mem_union.mp hrpart with hlc | hright
    · rcases Finset.mem_union.mp hlc with hleft | hcut
      · exact (hr hleft).elim
      · exact Finset.mem_union_right _ hcut
    · exact (S.separated q hq r hright hqr).elim
  · exact Finset.mem_union_left _ (hboundary q (S.left_subset hq) r hrU hqr)

theorem right_boundary {T : Finset (Fin N)} (S : BalancedSeparator G U)
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → G.Adj q r → r ∈ T) :
    ∀ q ∈ S.right, ∀ r, r ∉ S.right → G.Adj q r → r ∈ T ∪ S.cut := by
  intro q hq r hr hqr
  by_cases hrU : r ∈ U
  · have hrpart : r ∈ S.left ∪ S.cut ∪ S.right := by rwa [S.partition]
    rcases Finset.mem_union.mp hrpart with hlc | hright
    · rcases Finset.mem_union.mp hlc with hleft | hcut
      · exact (S.separated r hleft q hq (G.adj_symm hqr)).elim
      · exact Finset.mem_union_right _ hcut
    · exact (hr hright).elim
  · exact Finset.mem_union_left _ (hboundary q (S.right_subset hq) r hrU hqr)

theorem sides_boundary {T : Finset (Fin N)} (S : BalancedSeparator G U)
    (hboundary : ∀ q ∈ U, ∀ r, r ∉ U → G.Adj q r → r ∈ T) :
    ∀ q ∈ S.left ∪ S.right, ∀ r, r ∉ S.left ∪ S.right →
      G.Adj q r → r ∈ T ∪ S.cut := by
  intro q hq r hr hqr
  rcases Finset.mem_union.mp hq with hleft | hright
  · apply S.left_boundary hboundary q hleft r ?_ hqr
    exact fun h => hr (Finset.mem_union_left _ h)
  · apply S.right_boundary hboundary q hright r ?_ hqr
    exact fun h => hr (Finset.mem_union_right _ h)

theorem subset_sides_union_ancestors (S : BalancedSeparator G U) (T : Finset (Fin N)) :
    U ⊆ (S.left ∪ S.right) ∪ (T ∪ S.cut) := by
  intro q hq
  have hqpart : q ∈ S.left ∪ S.cut ∪ S.right := by rwa [S.partition]
  rcases Finset.mem_union.mp hqpart with hlc | hright
  · rcases Finset.mem_union.mp hlc with hleft | hcut
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hleft)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hcut)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hright)

end BalancedSeparator

/-- A recursive proof with every ancestor separator included in the boundary budget.
No expansion, cleaning, union, or BGKL property is assumed here: all three code
lemmas are the already-proved theorems from Correctability. -/
theorem correctable_of_boundary_budget
    {N : ℕ} (C : BinaryStabilizer N) (P : GeneratingPresentation C)
    (d : ℕ) (hd : C.DistanceAtLeast d) (B K c : ℝ)
    (hK : 0 < K) (hBK : B ≤ K)
    (hcontract : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 3 * v ≤ 2 * u →
      B * u ^ c + K * v ^ c ≤ K * u ^ c)
    (hsep : ∀ U : Finset (Fin N),
      ∃ S : BalancedSeparator P.graph U, (S.cut.card : ℝ) ≤ B * (U.card : ℝ) ^ c) :
    ∀ U T : Finset (Fin N),
      (∀ q ∈ U, ∀ r, r ∉ U → P.graph.Adj q r → r ∈ T) →
      (T.card : ℝ) + K * (U.card : ℝ) ^ c < (d : ℝ) →
      C.Correctable U := by
  classical
  intro U
  refine Finset.strongInductionOn U ?_
  intro U ih T hboundary hbudget
  by_cases hsmall : U.card < d
  · exact C.correctable_of_card_lt_distance d hd U hsmall
  have hpow : 0 ≤ (U.card : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdposR : (0 : ℝ) < d :=
    lt_of_le_of_lt (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hK.le hpow)) hbudget
  have hdpos : 0 < d := by exact_mod_cast hdposR
  have hUpos : 0 < U.card := by omega
  obtain ⟨S, hcut⟩ := hsep U
  have hleftcard : S.left.card < U.card := by
    have := S.left_balanced
    omega
  have hrightcard : S.right.card < U.card := by
    have := S.right_balanced
    omega
  have hleftStrict : S.left ⊂ U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨S.left_subset, ?_⟩
    intro heq
    rw [heq] at hleftcard
    exact (lt_irrefl _ hleftcard)
  have hrightStrict : S.right ⊂ U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨S.right_subset, ?_⟩
    intro heq
    rw [heq] at hrightcard
    exact (lt_irrefl _ hrightcard)
  let T' := T ∪ S.cut
  have hTcard : (T'.card : ℝ) ≤ (T.card : ℝ) + (S.cut.card : ℝ) := by
    exact_mod_cast Finset.card_union_le T S.cut
  have hTbound : (T'.card : ℝ) ≤ (T.card : ℝ) + B * (U.card : ℝ) ^ c :=
    hTcard.trans (by linarith only [hcut])
  have hTsmallR : (T'.card : ℝ) < d := by
    calc
      (T'.card : ℝ) ≤ (T.card : ℝ) + B * (U.card : ℝ) ^ c := hTbound
      _ ≤ (T.card : ℝ) + K * (U.card : ℝ) ^ c := by
        have hscaled := mul_le_mul_of_nonneg_right hBK hpow
        linarith only [hscaled]
      _ < d := hbudget
  have hTsmall : T'.card < d := by exact_mod_cast hTsmallR
  have hleftBalanceR : 3 * (S.left.card : ℝ) ≤ 2 * (U.card : ℝ) := by
    exact_mod_cast S.left_balanced
  have hrightBalanceR : 3 * (S.right.card : ℝ) ≤ 2 * (U.card : ℝ) := by
    exact_mod_cast S.right_balanced
  have hleftContract := hcontract (U.card : ℝ) (S.left.card : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hleftBalanceR
  have hrightContract := hcontract (U.card : ℝ) (S.right.card : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hrightBalanceR
  have hleftBudget : (T'.card : ℝ) + K * (S.left.card : ℝ) ^ c < d := by
    linarith
  have hrightBudget : (T'.card : ℝ) + K * (S.right.card : ℝ) ^ c < d := by
    linarith
  have hleftCorrect := ih S.left hleftStrict T' (S.left_boundary hboundary) hleftBudget
  have hrightCorrect := ih S.right hrightStrict T' (S.right_boundary hboundary) hrightBudget
  have hsidesCorrect :=
    P.correctable_union_of_separated hleftCorrect hrightCorrect S.left_right S.separated
  have hTCorrect := C.correctable_of_card_lt_distance d hd T' hTsmall
  have hbig := P.correctable_union_of_boundary hsidesCorrect hTCorrect
    (S.sides_boundary hboundary)
  exact hbig.mono (S.subset_sides_union_ancestors T)

/-- The entire ambient space becomes correctable if its distance exceeds the
proved cumulative-separator budget; a nonempty logical sector excludes this. -/
theorem distance_le_separator_budget
    {N : ℕ} (C : BinaryStabilizer N) (P : GeneratingPresentation C)
    (d : ℕ) (hd : C.DistanceAtLeast d) (hlogical : C.HasLogical)
    (B K c : ℝ) (hK : 0 < K) (hBK : B ≤ K)
    (hcontract : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 3 * v ≤ 2 * u →
      B * u ^ c + K * v ^ c ≤ K * u ^ c)
    (hsep : ∀ U : Finset (Fin N),
      ∃ S : BalancedSeparator P.graph U, (S.cut.card : ℝ) ≤ B * (U.card : ℝ) ^ c) :
    (d : ℝ) ≤ K * (N : ℝ) ^ c := by
  by_contra h
  have hlt : K * (N : ℝ) ^ c < d := lt_of_not_ge h
  have hcorrect := correctable_of_boundary_budget C P d hd B K c hK hBK hcontract hsep
    Finset.univ ∅ (by intro q hq r hr; exact (hr (Finset.mem_univ r)).elim) (by
      simpa only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.card_univ,
        Fintype.card_fin] using hlt)
  exact C.not_correctable_univ hlogical hcorrect

end FractionalDimension
