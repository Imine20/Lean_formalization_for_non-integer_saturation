import FractionalDimension.KPHamming

namespace FractionalDimension.KPPropertyStar
open GKDistance GKLocalExistence KPGrassmannian KPFixedDimension KPIntersection KPSparse
open scoped BigOperators
variable {K : Type*} [Fintype K]

/-- A concrete Hamming-ball bound gives exponentially small sparse-test failure
in the fixed-dimensional ensemble. These are numerical conditions, not assumed
probability estimates or successful-code certificates. -/
theorem sparseBadDimension_decay (u m t s : ℕ) (hs : 1 ≤ s)
    (hu : u ≤ Fintype.card K) (hc : 16*s ≤ Fintype.card K-u)
    (hm : m ≤ 16*s) (hb : (hammingBall (K := K) t).card ≤ 2^s) :
    (sparseBadDimension (K := K) u m t).card * 2^(s*m) ≤
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
  let k := (m+1)/2
  let A := s*m+(m-k+1)*k
  have hk : m ≤ 2*k ∧ k ≤ m := by dsimp [k]; omega
  have hmk : m-k+1 ≤ 12*s := by dsimp [k]; omega
  have he : A+s*m ≤ k*(Fintype.card K-u) := by
    have h1 := Nat.mul_le_mul_left (2*s) hk.1
    have h2 := Nat.mul_le_mul_right k hmk
    have h3 := Nat.mul_le_mul_left k hc
    dsimp [A]
    nlinarith
  have hpow : (hammingBall (K := K) t).card^m * 2^((m-k+1)*k) ≤ 2^A := by
    have h := Nat.mul_le_mul_right (2^((m-k+1)*k)) (Nat.pow_le_pow_left hb m)
    simpa [A, ← pow_mul, ← pow_add] using h
  have h := (sparseBadDimension_scaled_le (K := K) u m t hu).trans (Nat.mul_le_mul_right _ hpow)
  have hlow : (sparseBadDimension (K := K) u m t).card * 2^(s*m) * 2^A ≤
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card * 2^A := by
    calc
      _ = (sparseBadDimension (K := K) u m t).card * 2^(A+s*m) := by rw [Nat.mul_assoc, ← pow_add, Nat.add_comm (s*m) A]
      _ ≤ (sparseBadDimension (K := K) u m t).card * 2^(k*(Fintype.card K-u)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
      _ ≤ _ := by simpa [k, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_right hlow (by positivity)

/-- The full Property (*) failure probability is bounded by a finite geometric sum. -/
theorem propertyStarBad_fraction_le (u r t s : ℕ) (hs : 1 ≤ s)
    (hu : u ≤ Fintype.card K) (hc : 16*s ≤ Fintype.card K-u)
    (hr : r ≤ 16*s) (hb : (hammingBall (K := K) t).card ≤ 2^s) :
    ((propertyStarBad (K := K) u r t).card : ℚ) /
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card ≤
        ∑ m ∈ Finset.Icc 1 r, 1 / (2 : ℚ)^(s*m) := by
  classical
  have hp : (0 : ℚ) < (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card :=
    by exact_mod_cast ensemble_card_pos u hu
  have hcard : (propertyStarBad (K := K) u r t).card ≤
      ∑ m ∈ Finset.Icc 1 r, (sparseBadDimension (K := K) u m t).card := Finset.card_biUnion_le
  calc
    _ ≤ (∑ m ∈ Finset.Icc 1 r, ((sparseBadDimension (K := K) u m t).card : ℚ)) /
        (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := by
      apply div_le_div_of_nonneg_right _ hp.le
      exact_mod_cast hcard
    _ = ∑ m ∈ Finset.Icc 1 r, ((sparseBadDimension (K := K) u m t).card : ℚ) /
        (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card := Finset.sum_div _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      apply (div_le_div_iff₀ hp (by positivity)).mpr
      have h := sparseBadDimension_decay (K := K) u m t s hs hu hc
        ((Finset.mem_Icc.mp hm).2.trans hr) hb
      simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (show ((sparseBadDimension (K := K) u m t).card * 2^(s*m) : ℚ) ≤
          (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card by exact_mod_cast h)

/-- A finite geometric tail with ratio at most one quarter has mass at most one third. -/
theorem geometric_failure_le_third (s r : ℕ) (hs : 2 ≤ s) :
    (∑ m ∈ Finset.Icc 1 r, 1 / (2 : ℚ)^(s*m)) ≤ 1/3 := by
  have he (r : ℕ) :
      3 * (∑ m ∈ Finset.Icc 1 r, (1/4 : ℚ)^m) = 1 - (1/4 : ℚ)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
      nlinarith
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 r, (1/4 : ℚ)^m := by
      apply Finset.sum_le_sum
      intro m hm
      rw [one_div_pow]
      apply one_div_le_one_div_of_le (by positivity)
      have hp : (4 : ℚ) ≤ 2^s := by
        have h : (2 : ℕ)^2 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
        exact_mod_cast h
      simpa [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 4) hp m
    _ ≤ _ := by
      have hp : (0 : ℚ) ≤ (1/4 : ℚ)^r := by positivity
      nlinarith [he r]

/-- A genuine uniform fixed-dimension Property (*) failure bound of one third. -/
theorem propertyStarBad_fraction_le_third (u r t s : ℕ) (hs : 2 ≤ s)
    (hu : u ≤ Fintype.card K) (hc : 16*s ≤ Fintype.card K-u)
    (hr : r ≤ 16*s) (hb : (hammingBall (K := K) t).card ≤ 2^s) :
    ((propertyStarBad (K := K) u r t).card : ℚ) /
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card ≤ 1/3 :=
  (propertyStarBad_fraction_le u r t s (by omega) hu hc hr hb).trans
    (geometric_failure_le_third s r hs)

/-- Exponentially small total sparse failure, without an asymptotic assumption. -/
theorem geometric_failure_le_twice_first (s r : ℕ) (hs : 1 ≤ s) :
    (∑ m ∈ Finset.Icc 1 r, 1 / (2 : ℚ)^(s*m)) ≤ 2/(2 : ℚ)^s := by
  let q : ℚ := 1/(2 : ℚ)^s
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqhalf : q ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h : (2 : ℕ)^1 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
    exact_mod_cast h
  have he (r : ℕ) :
      (1-q) * (∑ m ∈ Finset.Icc 1 r, q^m) = q*(1-q^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
      nlinarith
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 r, q^m := Finset.sum_nonneg (fun _ _ => pow_nonneg hq _)
  have hp : 0 ≤ q^r := pow_nonneg hq r
  have hmul : 0 ≤ (1/2-q)*(∑ m ∈ Finset.Icc 1 r, q^m) := mul_nonneg (by linarith) hsum
  have ht : (∑ m ∈ Finset.Icc 1 r, q^m) ≤ 2*q := by nlinarith [he r, mul_nonneg hq hp]
  simpa [q, pow_mul, one_div_pow, div_eq_mul_inv] using ht

/-- The full fixed-dimensional Property (*) bad event has an explicit
exponentially decaying bound whenever the numerical conditions hold. -/
theorem propertyStarBad_fraction_le_exponential (u r t s : ℕ) (hs : 1 ≤ s)
    (hu : u ≤ Fintype.card K) (hc : 16*s ≤ Fintype.card K-u)
    (hr : r ≤ 16*s) (hb : (hammingBall (K := K) t).card ≤ 2^s) :
    ((propertyStarBad (K := K) u r t).card : ℚ) /
      (subspacesWithin (⊤ : Submodule F2 (K → F2)) u).card ≤ 2/(2 : ℚ)^s :=
  (propertyStarBad_fraction_le u r t s hs hu hc hr hb).trans
    (geometric_failure_le_twice_first s r hs)

end FractionalDimension.KPPropertyStar
