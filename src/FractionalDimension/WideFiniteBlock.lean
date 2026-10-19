import FractionalDimension.WideCompressionDecay
import FractionalDimension.WideBackward

set_option maxHeartbeats 3000000
namespace FractionalDimension.WideFiniteBlock
open scoped BigOperators
open FractionalDimension.WideReplacement
open FractionalDimension.WideCompression
noncomputable section

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orthogonalEvolution (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E) (r n : ℕ) :=
  evolve (fun i => (L i).comp (ContinuousLinearMap.id ℝ E - P)) r n

/-- Chronological form of backward last-exit decomposition. Its orthogonal
suffix is the adjoint of the actual backward residual, not a reordered factor. -/
theorem last_exit_forward (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E)
    (v : E) (r n : ℕ) :
    evolve L r n v = orthogonalEvolution L P r n v +
      ∑ j ∈ Finset.range n, orthogonalEvolution L P (r+j+1) (n-1-j)
        (L (r+j) (P (evolve L r j v))) := by
  induction n with
  | zero => simp [evolve, orthogonalEvolution]
  | succ n ih =>
    let Q := ContinuousLinearMap.id ℝ E - P
    have hs : (∑ j ∈ Finset.range n, orthogonalEvolution L P (r+j+1) (n-j)
        (L (r+j) (P (evolve L r j v)))) =
        L (r+n) (Q (∑ j ∈ Finset.range n, orthogonalEvolution L P (r+j+1) (n-1-j)
          (L (r+j) (P (evolve L r j v))))) := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hn : n-j = (n-1-j)+1 := by omega
      simp only [hn, orthogonalEvolution, evolve, ContinuousLinearMap.comp_apply,
        show r+j+1+(n-1-j) = r+n by omega]
      rfl
    have hsplit : L (r+n) (evolve L r n v) =
        L (r+n) (Q (evolve L r n v)) + L (r+n) (P (evolve L r n v)) := by
      simp [Q, map_sub]
    change L (r+n) (evolve L r n v) = _
    rw [hsplit]
    conv_lhs => arg 1; rw [ih, map_add, map_add]
    rw [Finset.sum_range_succ]
    simp only [show n+1-1 = n by omega, Nat.sub_self]
    change L (r+n) (Q (orthogonalEvolution L P r n v)) +
      L (r+n) (Q (∑ j ∈ Finset.range n, orthogonalEvolution L P (r+j+1) (n-1-j)
        (L (r+j) (P (evolve L r j v))))) + L (r+n) (P (evolve L r n v)) =
      L (r+n) (Q (orthogonalEvolution L P r n v)) +
      ((∑ j ∈ Finset.range n, orthogonalEvolution L P (r+j+1) (n-j)
        (L (r+j) (P (evolve L r j v)))) + L (r+n) (P (evolve L r n v)))
    rw [hs]
    abel

/-- Exact finite double expansion; all sums have explicit finite ranges. -/
theorem double_expansion (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E) (v : E) (s : ℕ) :
    evolve L 0 s v = residual L P v s +
      (∑ i ∈ Finset.range s, orthogonalEvolution L P i (s-i) (P (residual L P v i))) +
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range (s-i),
        orthogonalEvolution L P (i+j+1) (s-i-1-j)
          (L (i+j) (P (evolve L i j (P (residual L P v i))))) := by
  rw [first_entry]
  have he : (∑ i ∈ Finset.range s, evolve L i (s-i) (P (residual L P v i))) =
      ∑ i ∈ Finset.range s, (orthogonalEvolution L P i (s-i) (P (residual L P v i)) +
        ∑ j ∈ Finset.range (s-i), orthogonalEvolution L P (i+j+1) (s-i-1-j)
          (L (i+j) (P (evolve L i j (P (residual L P v i)))))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact last_exit_forward L P _ i (s-i)
  rw [he, Finset.sum_add_distrib]
  abel

/-- Norm bound for every actual orthogonal suffix. -/
theorem orthogonalEvolution_bound (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E)
    (l : ℝ) (hl : 0 ≤ l)
    (hstep : ∀ i, ‖(L i).comp (ContinuousLinearMap.id ℝ E - P)‖ ≤ l)
    (v : E) (r n : ℕ) : ‖orthogonalEvolution L P r n v‖ ≤ l^n * ‖v‖ := by
  induction n with
  | zero => simp [orthogonalEvolution, evolve]
  | succ n ih =>
    let T := (L (r+n)).comp (ContinuousLinearMap.id ℝ E - P)
    change ‖T (orthogonalEvolution L P r n v)‖ ≤ _
    calc
      _ ≤ ‖T‖ * ‖orthogonalEvolution L P r n v‖ := T.le_opNorm _
      _ ≤ l * (l^n * ‖v‖) := mul_le_mul (hstep _) ih (norm_nonneg _) hl
      _ = l^(n+1) * ‖v‖ := by ring

theorem residual_eq_orthogonalEvolution (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E)
    (v : E) (n : ℕ) : residual L P v n = orthogonalEvolution L P 0 n v := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [WideReplacement.residual, orthogonalEvolution, evolve,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, zero_add, ih]

/-- Finite double-expansion estimate. The compression input is later discharged
by compressed_subinterval_decay for the concrete wide operators. -/
theorem finite_block_bound (L : ℕ → E →L[ℝ] E) (P : E →L[ℝ] E)
    (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) (s : ℕ) (hs : 3 ≤ s)
    (hP : ‖P‖ ≤ 1) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hstep : ∀ i, ‖(L i).comp (ContinuousLinearMap.id ℝ E - P)‖ ≤ l)
    (hcompress : ∀ r n, r+n ≤ s → ‖(P.comp (evolve L r n)).comp P‖ ≤ l^(2*(n/2))) :
    ‖evolve L 0 s‖ ≤ l^s + (s : ℝ)*l^(s-1) + (s : ℝ)^2*l^(s-3) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hres (i : ℕ) : ‖residual L P v i‖ ≤ l^i * ‖v‖ := by
    rw [residual_eq_orthogonalEvolution]
    exact orthogonalEvolution_bound L P l hl hstep v 0 i
  have hsingle (i : ℕ) (hi : i < s) :
      ‖orthogonalEvolution L P i (s-i) (P (residual L P v i))‖ ≤ l^(s-1) * ‖v‖ := by
    have hpv : ‖P (residual L P v i)‖ ≤ l^i * ‖v‖ := by
      calc
        _ ≤ ‖P‖ * ‖residual L P v i‖ := P.le_opNorm _
        _ ≤ 1 * (l^i * ‖v‖) := mul_le_mul hP (hres i) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    calc
      _ ≤ l^(s-i) * ‖P (residual L P v i)‖ := orthogonalEvolution_bound L P l hl hstep _ _ _
      _ ≤ l^(s-i) * (l^i * ‖v‖) := mul_le_mul_of_nonneg_left hpv (pow_nonneg hl _)
      _ = l^s * ‖v‖ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ l^(s-1) * ‖v‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hl hl1 (by omega)) (norm_nonneg _)
  have hdouble (i j : ℕ) (hi : i < s) (hj : j < s-i) :
      ‖orthogonalEvolution L P (i+j+1) (s-i-1-j)
        (L (i+j) (P (evolve L i j (P (residual L P v i)))))‖ ≤ l^(s-3) * ‖v‖ := by
    have hmid : ‖P (evolve L i j (P (residual L P v i)))‖ ≤
        l^(2*(j/2)) * (l^i * ‖v‖) := by
      let C := (P.comp (evolve L i j)).comp P
      change ‖C (residual L P v i)‖ ≤ _
      exact (C.le_opNorm _).trans (mul_le_mul (hcompress i j (by omega))
        (hres i) (norm_nonneg _) (by positivity))
    have hexp : s-3 ≤ (s-i-1-j) + 2*(j/2) + i := by omega
    calc
      _ ≤ l^(s-i-1-j) * ‖L (i+j) (P (evolve L i j (P (residual L P v i))))‖ :=
        orthogonalEvolution_bound L P l hl hstep _ _ _
      _ ≤ l^(s-i-1-j) * (1 * (l^(2*(j/2)) * (l^i * ‖v‖))) :=
        mul_le_mul_of_nonneg_left
          (((L (i+j)).le_opNorm _).trans (mul_le_mul (hL _) hmid (norm_nonneg _) (by norm_num)))
          (by positivity)
      _ = l^((s-i-1-j)+2*(j/2)+i) * ‖v‖ := by simp only [pow_add]; ring
      _ ≤ l^(s-3) * ‖v‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hl hl1 hexp) (norm_nonneg _)
  have hsumsingle : (∑ i ∈ Finset.range s,
      ‖orthogonalEvolution L P i (s-i) (P (residual L P v i))‖) ≤
      (s : ℝ) * (l^(s-1) * ‖v‖) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range s, l^(s-1) * ‖v‖ :=
        Finset.sum_le_sum fun i hi => hsingle i (Finset.mem_range.mp hi)
      _ = _ := by simp
  have hsumdouble : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range (s-i),
      ‖orthogonalEvolution L P (i+j+1) (s-i-1-j)
        (L (i+j) (P (evolve L i j (P (residual L P v i)))))‖) ≤
      (s : ℝ)^2 * (l^(s-3) * ‖v‖) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range s, (s : ℝ) * (l^(s-3) * ‖v‖) := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ _j ∈ Finset.range (s-i), l^(s-3) * ‖v‖ :=
            Finset.sum_le_sum fun j hj => hdouble i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
          _ = (s-i : ℕ) * (l^(s-3) * ‖v‖) := by simp
          _ ≤ (s : ℝ) * (l^(s-3) * ‖v‖) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s i) (by positivity)
      _ = _ := by simp; ring
  rw [double_expansion L P v s]
  calc
    _ ≤ ‖residual L P v s‖ +
        ‖∑ i ∈ Finset.range s, orthogonalEvolution L P i (s-i) (P (residual L P v i))‖ +
        ‖∑ i ∈ Finset.range s, ∑ j ∈ Finset.range (s-i),
          orthogonalEvolution L P (i+j+1) (s-i-1-j)
            (L (i+j) (P (evolve L i j (P (residual L P v i)))))‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (l^s * ‖v‖) + (s : ℝ) * (l^(s-1) * ‖v‖) +
        (s : ℝ)^2 * (l^(s-3) * ‖v‖) := by
      apply add_le_add
      · exact add_le_add (hres s) ((norm_sum_le _ _).trans hsumsingle)
      · apply le_trans (norm_sum_le _ _)
        apply le_trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
        exact hsumdouble
    _ = _ := by ring

/-- Ordered concatenation, with no reversal of noncommuting factors. -/
theorem evolve_add (L : ℕ → E →L[ℝ] E) (r m n : ℕ) :
    evolve L r (m+n) = (evolve L (r+m) n).comp (evolve L r m) := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    rw [show m+(n+1) = (m+n)+1 by omega, evolve, evolve, ih]
    simp only [ContinuousLinearMap.comp_assoc, Nat.add_assoc]

theorem evolve_shift (L : ℕ → E →L[ℝ] E) (r : ℕ)
    (h : ∀ i, L (r+i) = L i) (n : ℕ) : evolve L r n = evolve L 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [evolve, h, ih, zero_add]

theorem evolve_contraction (L : ℕ → E →L[ℝ] E) (hL : ∀ i, ‖L i‖ ≤ 1) (r n : ℕ) :
    ‖evolve L r n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  suffices ‖evolve L r n v‖ ≤ ‖v‖ by simpa
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change ‖L (r+n) (evolve L r n v)‖ ≤ _
    exact ((L (r+n)).le_opNorm _).trans (by nlinarith [hL (r+n), norm_nonneg (evolve L r n v)])

/-- Periodic repeated blocks with arbitrary leftover steps. -/
theorem periodic_blocks (L : ℕ → E →L[ℝ] E) (s : ℕ) (hs : 0 < s)
    (hperiod : ∀ q i, L (q*s+i) = L i) (hL : ∀ i, ‖L i‖ ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (hblock : ‖evolve L 0 s‖ ≤ c) (N : ℕ) :
    ‖evolve L 0 N‖ ≤ c^(N/s) := by
  have hblocks (q : ℕ) : ‖evolve L 0 (q*s)‖ ≤ c^q := by
    induction q with
    | zero => simpa only [zero_mul, pow_zero] using evolve_contraction L hL 0 0
    | succ q ih =>
      rw [Nat.succ_mul, evolve_add]
      simp only [zero_add]
      rw [evolve_shift L (q*s) (hperiod q)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa only [pow_succ'] using mul_le_mul hblock ih (norm_nonneg _) hc)
  have hN : N = (N/s)*s + N%s := by
    have hh := Nat.mod_add_div N s
    rw [Nat.mul_comm] at hh
    omega
  conv_lhs => rw [hN, evolve_add]
  simp only [zero_add]
  calc
    _ ≤ ‖evolve L ((N/s)*s) (N%s)‖ * ‖evolve L 0 ((N/s)*s)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * c^(N/s) := mul_le_mul (evolve_contraction L hL _ _) (hblocks _)
      (norm_nonneg _) (by norm_num)
    _ = c^(N/s) := one_mul _

end Algebra
section Concrete
variable {X D J K : Type*} [Fintype X] [Nonempty X] [Fintype D] [Group D]
  [Fintype J] [Nonempty J] [Fintype K] [Nonempty K] {s : ℕ} [NeZero s]

/-- Actual finite s-block estimate. The only expansion/bias hypotheses concern
the genuine auxiliary graph and explicit base adjacency and average fiber. -/
theorem actual_finite_block (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (lX b : ℝ) (hlX : 0 ≤ lX) (hb : 0 ≤ b)
    (herror : ‖baseAdjacency (K := K) R - baseProjection (X := X) (K := K)‖ ≤ lX)
    (hbias : ‖((baseProjection (X := X) (K := K)).comp (baseFiber F hF)).comp
      (baseProjection (X := X) (K := K))‖ ≤ b)
    (hparam : b+2*lX ≤ l^2) (hs : 3 ≤ s) :
    ‖evolve (wideOperator R t l h hl F hF) 0 s‖ ≤
      l^s + (s : ℝ)*l^(s-1) + (s : ℝ)^2*l^(s-3) := by
  exact finite_block_bound (wideOperator R t l h hl F hF)
    (cloudProjection (X := X × K) (Y := Fin s → D)) l h.1 hl s hs cloudProjection_norm
    (wideOperator_norm R t l h hl F hF)
    (FractionalDimension.WideBackward.wide_orthogonal_opNorm R t l h hl F hF)
    (fun r n hn => compressed_subinterval_decay R t l h hl F hF lX b hlX hb
      herror hbias hparam r n hn)

/-- Actual repeated finite blocks; leftover factors are contractions. -/
theorem actual_repeated_blocks (R : OuterRotation X D) (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : X → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (lX b : ℝ) (hlX : 0 ≤ lX) (hb : 0 ≤ b)
    (herror : ‖baseAdjacency (K := K) R - baseProjection (X := X) (K := K)‖ ≤ lX)
    (hbias : ‖((baseProjection (X := X) (K := K)).comp (baseFiber F hF)).comp
      (baseProjection (X := X) (K := K))‖ ≤ b)
    (hparam : b+2*lX ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    ‖evolve (wideOperator R t l h hl F hF) 0 N‖ ≤
      (l^s + (s : ℝ)*l^(s-1) + (s : ℝ)^2*l^(s-3))^(N/s) := by
  have hl0 := h.1
  apply periodic_blocks (wideOperator R t l h hl F hF) s (NeZero.pos s)
    ?_ (wideOperator_norm R t l h hl F hF) _ (by positivity)
    (actual_finite_block R t l h hl F hF lX b hlX hb herror hbias hparam hs) N
  intro q i
  unfold wideOperator
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]

end Concrete

end
end FractionalDimension.WideFiniteBlock
