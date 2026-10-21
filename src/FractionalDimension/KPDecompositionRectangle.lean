import FractionalDimension.GKTensor

namespace FractionalDimension.KPDecompositionRectangle
open GKDistance
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Applying any linear operator to columns preserves the actual row code. -/
theorem column_operator_rowSpace (P : (I → F2) →ₗ[F2] (I → F2))
    (CB : Submodule F2 (J → F2)) (x : I → J → F2)
    (hx : x ∈ rowSpace CB) : (fun i j => P (fun k => x k j) i) ∈ rowSpace CB := by
  classical
  intro i
  have he (j : J) : (fun k => x k j) = ∑ k : I, x k j • Pi.single k 1 := by
    ext k
    simp [Pi.single_apply, mul_ite]
  have hf : (fun j => P (fun k => x k j) i) =
      ∑ k : I, (P (Pi.single k 1) i) • x k := by
    ext j
    rw [he, map_sum]
    simp [Finset.sum_apply, mul_comm]
  change (fun j => P (fun k => x k j) i) ∈ CB
  rw [hf]
  exact CB.sum_mem (fun k _ => CB.smul_mem _ (hx k))

/-- A linear retraction onto a code can be chosen to depend only on an
information set. Injectivity is the concrete restriction condition. -/
theorem information_retraction (CA : Submodule F2 (I → F2)) (A : Set I)
    (hinj : Function.Injective (fun x : CA => fun i : A => x.val i)) :
    ∃ P : (I → F2) →ₗ[F2] (I → F2),
      (∀ x, P x ∈ CA) ∧ (∀ x ∈ CA, P x = x) ∧
      (∀ x, (∀ i ∈ A, x i = 0) → P x = 0) := by
  let f : CA →ₗ[F2] (A → F2) :=
    { toFun := fun x i => x.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let res : (I → F2) →ₗ[F2] (A → F2) :=
    { toFun := fun x i => x i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨CA.subtype.comp (g.comp res), ?_, ?_, ?_⟩
  · intro x; exact (g (res x)).property
  · intro x hx
    have h := LinearMap.congr_fun hg (⟨x,hx⟩ : CA)
    exact congrArg Subtype.val h
  · intro x hx
    have hz : res x = 0 := by ext i; exact hx i i.property
    simp [hz]

/-- Zero rectangle decomposition for the frozen sum code. The components are
supported on columns outside B and rows outside A, respectively. -/
theorem zero_rectangle_decomposition
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (A : Set I) (B : Set J)
    (hA : Function.Injective (fun x : CA => fun i : A => x.val i))
    (hB : Function.Injective (fun x : CB => fun j : B => x.val j))
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB)
    (hz : ∀ i ∈ A, ∀ j ∈ B, x i j = 0) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c + r ∧
      (∀ j ∈ B, (fun i => c i j) = 0) ∧ (∀ i ∈ A, r i = 0) := by
  obtain ⟨P, hP, hfix, hzero⟩ := information_retraction CA A hA
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
  let c : I → J → F2 := fun i j => P (fun k => x k j) i
  let r := x - c
  have hc : c ∈ colSpace CA := fun j => hP _
  have hvP := column_operator_rowSpace P CB v hv
  have he : r = v - (fun i j => P (fun k => v k j) i) := by
    ext i j
    have hcol : (fun k => x k j) = (fun k => u k j) + (fun k => v k j) := by
      rw [← huv]; rfl
    change x i j - P (fun k => x k j) i = _
    rw [hcol, map_add, hfix _ (hu j)]
    have hij := congrFun (congrFun huv i) j
    change u i j + v i j = x i j at hij
    rw [← hij]
    simp
  have hr : r ∈ rowSpace CB := by rw [he]; exact (rowSpace CB).sub_mem hv hvP
  have hcB : ∀ j ∈ B, (fun i => c i j) = 0 := by
    intro j hj
    exact hzero _ (fun i hi => hz i hi j hj)
  refine ⟨c, hc, r, hr, ?_, hcB, ?_⟩
  · dsimp [r]; abel
  · intro i hi
    have hres : (fun j : B => (⟨r i, hr i⟩ : CB).val j) =
        (fun j : B => (0 : CB).val j) := by
      ext j
      have hj := congrFun (hcB j j.property) i
      change x i j - c i j = 0
      rw [hz i hi j j.property, hj]; simp
    exact congrArg Subtype.val (hB hres)

/-- A word vanishing on A is supported on its complement. -/
theorem weight_le_complement {K : Type*} [Fintype K]
    (A : Set K) (x : K → F2) (hx : ∀ i ∈ A, x i = 0) :
    weight x ≤ Nat.card {i // i ∉ A} := by
  classical
  unfold weight
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun ha => hi (hx i ha)

/-- The usual distance condition really implies restriction injectivity;
no information-set certificate is postulated. -/
theorem restriction_injective_of_distance {K : Type*} [Fintype K]
    (C : Submodule F2 (K → F2)) (A : Set K) (d : ℕ)
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hA : Nat.card {i // i ∉ A} < d) :
    Function.Injective (fun x : C => fun i : A => x.val i) := by
  classical
  intro x y hxy
  have hz : ∀ i ∈ A, (x.val - y.val) i = 0 := by
    intro i hi
    have hh := congrFun hxy (⟨i,hi⟩ : A)
    exact sub_eq_zero.mpr hh
  have hzero : x.val - y.val = 0 := by
    by_contra hn
    have hlow := hd _ (C.sub_mem x.property y.property) hn
    have hupp := weight_le_complement A _ hz
    omega
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- The supported decomposition has precisely the active-line upper bound
needed by the product-expansion argument. -/
theorem zero_rectangle_active_bound
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (A : Set I) (B : Set J)
    (hA : Function.Injective (fun x : CA => fun i : A => x.val i))
    (hB : Function.Injective (fun x : CB => fun j : B => x.val j))
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB)
    (hz : ∀ i ∈ A, ∀ j ∈ B, x i j = 0) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c + r ∧
      nonzeroCols c + nonzeroRows r ≤
        Nat.card {j // j ∉ B} + Nat.card {i // i ∉ A} := by
  classical
  obtain ⟨c,hc,r,hr,he,hcB,hrA⟩ :=
    zero_rectangle_decomposition CA CB A B hA hB x hx hz
  refine ⟨c,hc,r,hr,he, Nat.add_le_add ?_ ?_⟩
  · unfold nonzeroCols weight
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun hb => hj (hcB j hb)
  · unfold nonzeroRows weight
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun ha => hi (hrA i ha)

/-- KP's zero-rectangle lemma with genuine minimum-distance hypotheses. -/
theorem zero_rectangle_of_distance
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (A : Set I) (B : Set J) (dA dB : ℕ)
    (hdA : ∀ u ∈ CA, u ≠ 0 → dA ≤ weight u)
    (hdB : ∀ v ∈ CB, v ≠ 0 → dB ≤ weight v)
    (hA : Nat.card {i // i ∉ A} < dA)
    (hB : Nat.card {j // j ∉ B} < dB)
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB)
    (hz : ∀ i ∈ A, ∀ j ∈ B, x i j = 0) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c + r ∧
      nonzeroCols c + nonzeroRows r ≤
        Nat.card {j // j ∉ B} + Nat.card {i // i ∉ A} :=
  zero_rectangle_active_bound CA CB A B
    (restriction_injective_of_distance CA A dA hdA hA)
    (restriction_injective_of_distance CB B dB hdB hB) x hx hz

/-- Count heavy coordinates without any probabilistic or entropy estimate. -/
theorem heavy_count_le {K : Type*} [Fintype K] (w : K → ℕ)
    (A : Set K) (t : ℕ) (ht : ∀ k, k ∉ A → t ≤ w k) :
    t * Nat.card {k // k ∉ A} ≤ ∑ k, w k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
  calc
    (Finset.univ.filter fun k => k ∉ A).card * t =
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ A), t := by simp
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k => k ∉ A), w k := by
      apply Finset.sum_le_sum
      intro k hk
      exact ht k (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k, w k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (by intros; omega)

/-- Both row and column weight sums are the frozen gridWeight. -/
theorem gridWeight_eq_row_sum (x : I → J → F2) :
    gridWeight x = ∑ i, weight (x i) := by
  classical
  let count : J → I → ℕ := fun j i => if x i j = 0 then 0 else 1
  calc
    gridWeight x = ∑ j : J, ∑ i : I, count j i := by
      unfold gridWeight
      apply Finset.sum_congr rfl
      intro j _
      unfold weight
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hzero : x i j = 0 <;> simp [count, hzero]
    _ = ∑ i : I, ∑ j : J, count j i :=
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := count)
    _ = ∑ i : I, weight (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold weight
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hzero : x i j = 0 <;> simp [count, hzero]

/-- A zero rectangle whose excluded lines are heavy gives the exact
quantitative decomposition inequality, with coefficient t/2. -/
theorem zero_rectangle_quantitative
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (A : Set I) (B : Set J)
    (hA : Function.Injective (fun x : CA => fun i : A => x.val i))
    (hB : Function.Injective (fun x : CB => fun j : B => x.val j))
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB)
    (hz : ∀ i ∈ A, ∀ j ∈ B, x i j = 0) (t : ℕ)
    (htA : ∀ i, i ∉ A → t ≤ weight (x i))
    (htB : ∀ j, j ∉ B → t ≤ weight (fun i => x i j)) :
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, x = c + r ∧
      ((t : ℝ) / 2) * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight x := by
  obtain ⟨c,hc,r,hr,he,hcount⟩ := zero_rectangle_active_bound CA CB A B hA hB x hx hz
  have hb := heavy_count_le (fun j => weight (fun i => x i j)) B t htB
  have ha := heavy_count_le (fun i => weight (x i)) A t htA
  rw [← gridWeight_eq_row_sum] at ha
  change t * Nat.card {j // j ∉ B} ≤ gridWeight x at hb
  have hh : t * (nonzeroCols c + nonzeroRows r) ≤ 2 * gridWeight x := by
    calc
      _ ≤ t * (Nat.card {j // j ∉ B} + Nat.card {i // i ∉ A}) :=
        Nat.mul_le_mul_left t hcount
      _ ≤ _ := by rw [Nat.mul_add]; omega
  refine ⟨c,hc,r,hr,he,?_⟩
  have hreal : (t : ℝ) * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤
      2 * (gridWeight x : ℝ) := by exact_mod_cast hh
  linarith

end FractionalDimension.KPDecompositionRectangle
