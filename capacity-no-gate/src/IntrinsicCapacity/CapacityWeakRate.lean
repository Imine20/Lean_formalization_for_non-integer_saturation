import FractionalDimension.CorrectableDimension
import FractionalDimension.LocalizedPartition
import FractionalDimension.LocalizedScale

namespace FractionalDimension.CapacityWeak

/-- At every integral scale, any vertex set can be cut into disjoint nonadjacent
pieces contained in ambient balls. The cut size is measured relative to that
vertex set, with one constant for all sets and scales. -/
def ScaleCutsAt {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (ball : Fin n → ℕ → Finset (Fin n))
    (K : ℝ) : Prop :=
  ∀ (U : Finset (Fin n)) (R : ℕ), 1 ≤ R →
    ∃ (J Z : Finset (Fin n)) (blocks : Fin n → Finset (Fin n)),
      J ⊆ U ∧ Z.biUnion blocks = U \ J ∧
      (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → Disjoint (blocks z) (blocks w)) ∧
      (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w →
        ∀ v ∈ blocks z, ∀ x ∈ blocks w, ¬ P.graph.Adj v x) ∧
      (∀ z ∈ Z, blocks z ⊆ ball z (2 * R)) ∧
      (R : ℝ) * (J.card : ℝ) ≤ K * (U.card : ℝ)

theorem correctable_complement_of_scale_cut {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (ball : Fin n → ℕ → Finset (Fin n))
    {K : ℝ} (hcuts : ScaleCutsAt P ball K) {R : ℕ} (hR : 1 ≤ R)
    (hball : ∀ x, C.Correctable (ball x (2 * R))) (U : Finset (Fin n)) :
    ∃ J : Finset (Fin n), J ⊆ U ∧ C.Correctable (U \ J) ∧
      (R : ℝ) * (J.card : ℝ) ≤ K * (U.card : ℝ) := by
  classical
  obtain ⟨J, Z, blocks, hJ, hcover, hdisjoint, hseparated, hsub, hsize⟩ :=
    hcuts U R hR
  refine ⟨J, hJ, ?_, hsize⟩
  rw [← hcover]
  exact P.correctable_biUnion_of_separated Z blocks
    (fun z hz => (hball z).mono (hsub z hz)) hdisjoint hseparated

/-- Two applications of the same cut estimate, first on all vertices and then
on the residual set, suffice for a quadratic saving in the logical count. -/
theorem encoded_bound_of_two_scale_cuts {n : ℕ} {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (ball : Fin n → ℕ → Finset (Fin n))
    {K : ℝ} (hK : 0 ≤ K) (hcuts : ScaleCutsAt P ball K)
    {R : ℕ} (hR : 1 ≤ R) (hball : ∀ x, C.Correctable (ball x (2 * R))) :
    (C.encodedQubits : ℝ) ≤ K ^ 2 * (n : ℝ) / (R : ℝ) ^ 2 := by
  classical
  obtain ⟨J₁, _, hfirst, hsize₁⟩ :=
    correctable_complement_of_scale_cut P ball hcuts hR hball Finset.univ
  obtain ⟨J₂, hJ₂, hsecond, hsize₂⟩ :=
    correctable_complement_of_scale_cut P ball hcuts hR hball J₁
  let A₁ := Finset.univ \ J₁
  let A₂ := J₁ \ J₂
  have hdis₁₂ : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv₁ hv₂
    exact (Finset.mem_sdiff.mp hv₁).2 (Finset.mem_sdiff.mp hv₂).1
  have hdis₁₃ : Disjoint A₁ J₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv₁ hv₂
    exact (Finset.mem_sdiff.mp hv₁).2 (hJ₂ hv₂)
  have hdis₂₃ : Disjoint A₂ J₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv₁ hv₂
    exact (Finset.mem_sdiff.mp hv₁).2 hv₂
  have hcover : A₁ ∪ A₂ ∪ J₂ = Finset.univ := by
    ext v
    have hv : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
    by_cases hv₂ : v ∈ J₂
    · simp [hv₂]
    · by_cases hv₁ : v ∈ J₁ <;> simp [A₁, A₂, hv, hv₁, hv₂]
  have hk : (C.encodedQubits : ℝ) ≤ (J₂.card : ℝ) := by
    exact_mod_cast C.correctable_tripartition_dimension_bound
      A₁ A₂ J₂ hfirst hsecond hdis₁₂ hdis₁₃ hdis₂₃ hcover
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  have hsize₁' : (R : ℝ) * (J₁.card : ℝ) ≤ K * (n : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hsize₁
  apply (le_div_iff₀ (sq_pos_of_pos hRpos)).mpr
  calc
    (C.encodedQubits : ℝ) * (R : ℝ) ^ 2 ≤ (J₂.card : ℝ) * (R : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ = (R : ℝ) * ((R : ℝ) * (J₂.card : ℝ)) := by ring
    _ ≤ (R : ℝ) * (K * (J₁.card : ℝ)) := mul_le_mul_of_nonneg_left hsize₂ hRpos.le
    _ = K * ((R : ℝ) * (J₁.card : ℝ)) := by ring
    _ ≤ K * (K * (n : ℝ)) := mul_le_mul_of_nonneg_left hsize₁' hK
    _ = K ^ 2 * (n : ℝ) := by ring

open LocalizedBound in
/-- Once the independent graph estimates have furnished cut data and
correctable balls, the rate bound is uniform over the complete code family. -/
theorem rateCapacity_of_scale_cuts_and_correctable_balls
    {n : ℕ → ℕ} (C : (m : ℕ) → BinaryStabilizer (n m))
    (P : (m : ℕ) → GeneratingPresentation (C m))
    (ball : (m : ℕ) → Fin (n m) → ℕ → Finset (Fin (n m)))
    (d : ℕ → ℕ) (β K Cstar : ℝ) (hβ : 1 < β) (hK : 0 ≤ K)
    (hCstar : 0 < Cstar) (hd : ∀ m, 0 < d m)
    (hcuts : ∀ m, ScaleCutsAt (P m) (ball m) K)
    (hball : ∀ m (R : ℕ), 1 ≤ R → Cstar * (R : ℝ) ^ (β - 1) < (d m : ℝ) →
      ∀ x, (C m).Correctable (ball m x R)) :
    ∃ A : ℝ, 0 < A ∧ ∀ m,
      ((C m).encodedQubits : ℝ) * (d m : ℝ) ^ (2 / (β - 1)) ≤ A * (n m : ℝ) := by
  have ha : 0 < β - 1 := by linarith
  obtain ⟨η, hη, _, hηsmall⟩ := exists_admissible_eta 1 Cstar (β - 1) (by norm_num) hCstar ha
  let B := max 1 (K ^ 2)
  have hB₁ : (1 : ℝ) ≤ B := le_max_left _ _
  have hB₂ : K ^ 2 ≤ B := le_max_right _ _
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  refine ⟨4 * B / η ^ 2, by positivity, ?_⟩
  intro m
  have hdp : 0 < (d m : ℝ) := by exact_mod_cast hd m
  by_cases hscale : 2 ≤ η * (d m : ℝ) ^ (1 / (β - 1))
  · let R : ℕ := ⌊η * (d m : ℝ) ^ (1 / (β - 1))⌋₊
    have hR : 1 ≤ R := by
      apply Nat.le_floor
      simpa only [Nat.cast_one] using (by norm_num : (1 : ℝ) ≤ 2).trans hscale
    have hsmall : Cstar * (2 * (R : ℝ)) ^ (β - 1) ≤ (d m : ℝ) / 2 := by
      simpa only [R] using
        floor_scale_sphere_small η (d m : ℝ) (β - 1) Cstar hη.le hdp ha hCstar.le hηsmall
    have hball' : ∀ x, (C m).Correctable (ball m x (2 * R)) := by
      intro x
      have hlt : Cstar * (2 * (R : ℝ)) ^ (β - 1) < (d m : ℝ) :=
        hsmall.trans_lt (by linarith)
      have hlt' : Cstar * ((2 * R : ℕ) : ℝ) ^ (β - 1) < (d m : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlt
      exact hball m (2 * R) (by omega) hlt' x
    have hbound := encoded_bound_of_two_scale_cuts (P m) (ball m) hK (hcuts m) hR hball'
    have hbound' : ((C m).encodedQubits : ℝ) ≤ B * (n m : ℝ) / (R : ℝ) ^ 2 := by
      apply hbound.trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB₂ (by positivity)) (sq_nonneg _)
    have hfloor : (η / 2) * (d m : ℝ) ^ (1 / (β - 1)) ≤ (R : ℝ) := by
      simpa only [R] using (floor_scale_bounds η (d m : ℝ) (β - 1) hscale).1
    exact tradeoff_of_scale_bound ((C m).encodedQubits : ℝ) (n m : ℝ) (d m : ℝ)
      η (β - 1) B R (by positivity) hdp hη (by omega) hfloor hbound'
  · let x := (d m : ℝ) ^ (1 / (β - 1))
    have hx : x ≤ 2 / η := (le_div_iff₀ hη).mpr (by
      have ht : η * x ≤ 2 := (lt_of_not_ge hscale).le
      simpa only [mul_comm] using ht)
    have hxsq : x ^ 2 ≤ (2 / η) ^ 2 := pow_le_pow_left₀ (by dsimp [x]; positivity) hx 2
    have hpow : (d m : ℝ) ^ (2 / (β - 1)) = x ^ 2 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdp.le]
      congr 1
      ring
    have hk : ((C m).encodedQubits : ℝ) ≤ (n m : ℝ) := by
      exact_mod_cast (C m).encodedQubits_le
    rw [hpow]
    calc
      ((C m).encodedQubits : ℝ) * x ^ 2 ≤ (n m : ℝ) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ ≤ (n m : ℝ) * (2 / η) ^ 2 := mul_le_mul_of_nonneg_left hxsq (by positivity)
      _ = (4 / η ^ 2) * (n m : ℝ) := by ring
      _ ≤ (4 * B / η ^ 2) * (n m : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        linarith

end FractionalDimension.CapacityWeak
