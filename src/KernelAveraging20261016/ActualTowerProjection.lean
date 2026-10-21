import KernelAveraging20261016.FiniteQuotient
import ConductorTower20261016.FixedBase
import FractionalDimension.AmbientFinitePrefix

/-!
Actual old/new decomposition for the ORIGINAL full SL(2,ZMod(3^n)) tower.

The kernel, projection, quotient function and fixed five occurrences are the
actual ones. Normalized norms and energies split exactly, and quotient descent
preserves the same normalized gap. Induction therefore introduces no loss at
each level. A finite prefix is discharged by the existing actual finite-group
theorems. The uniform estimate on new functions remains an honest analytic
premise; this module does not prove that estimate or a uniform ambient gap.

The optional final reduction restricts that premise to central-even new
functions. Its odd estimate is the already proved 2/5 contribution of the
original -I occurrence. No representation/eigenspace or word-trace estimate is
introduced. The analytic hypothesis remains explicit and unproved.
-/
open scoped BigOperators MatrixGroups Classical
namespace KernelAveraging20261016.ActualTowerProjection
open ConductorTower20261016 FractionalDimension.ConductorRestriction
open ConductorTower20261016.CentralParity20261016
noncomputable section
set_option maxHeartbeats 1800000

/-- Compatibility of the actual integral lift with the actual quotient maps. -/
theorem reduction_integral {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    reduction hmn (integralReduction n A) = integralReduction m A := by
  ext i j
  simp [reduction,ringReduction,integralReduction,Matrix.SpecialLinearGroup.map_apply_coe]

/-- Equality of ORDERED occurrence lists. Repetitions and identity reductions
are retained, so the normalized degree stays exactly five downstairs. -/
theorem reducedList_map_reduction {m n : ℕ} (hmn : m ≤ n) :
    (reducedList n).map (reduction hmn) = reducedList m := by
  change (ambientList.map (integralReduction n)).map (reduction hmn) =
    ambientList.map (integralReduction m)
  rw [List.map_map]
  congr 1
  funext A
  exact reduction_integral hmn A

/-- The original integral central letter maps to the original central letter. -/
theorem reduction_negOne {m n : ℕ} (hmn : m ≤ n) :
    reduction hmn (-1 : G n) = (-1 : G m) := by
  rw [← integralReduction_negOne n, reduction_integral, integralReduction_negOne m]

theorem reduction_neg {m n : ℕ} (hmn : m ≤ n) (x : G n) :
    reduction hmn (-x) = -(reduction hmn x) := by
  calc
    reduction hmn (-x) = reduction hmn ((-1 : G n)*x) := by rw [neg_one_mul]
    _ = (-1 : G m)*reduction hmn x := by rw [map_mul,reduction_negOne]
    _ = -(reduction hmn x) := by rw [neg_one_mul]

/-- Exactly the last reduction used in the original NewConductor definition. -/
def lastReduction (n : ℕ) : G (n+1) →* G n := reduction (Nat.le_succ n)

theorem lastReduction_surjective (n : ℕ) : Function.Surjective (lastReduction n) :=
  reduction_surjective (Nat.le_succ n)

theorem lastKernel_mem (n : ℕ) (x : G (n+1)) :
    x ∈ (lastReduction n).ker ↔ reduction (Nat.sub_le (n+1) 1) x = 1 := Iff.rfl

theorem last_reducedList_map (n : ℕ) :
    (reducedList (n+1)).map (lastReduction n) = reducedList n :=
  reducedList_map_reduction (Nat.le_succ n)

theorem lastReduction_neg (n : ℕ) (x : G (n+1)) :
    lastReduction n (-x) = -(lastReduction n x) := reduction_neg (Nat.le_succ n) x

/-- Average over the actual full last congruence kernel, on the RIGHT. -/
def lastOld (n : ℕ) (f : G (n+1) → ℝ) : G (n+1) → ℝ :=
  averageRight (lastReduction n).ker f

def lastNew (n : ℕ) (f : G (n+1) → ℝ) : G (n+1) → ℝ := f-lastOld n f

/-- A canonical expression for the actual downstairs quotient function. -/
def lastDescended (n : ℕ) (f : G (n+1) → ℝ) : G n → ℝ :=
  descended (lastReduction n) (lastReduction_surjective n) f

theorem lastDescended_pullback (n : ℕ) (f : G (n+1) → ℝ) :
    lastDescended n f ∘ lastReduction n = lastOld n f := by
  unfold lastDescended lastOld
  convert descended_pullback (lastReduction n) (lastReduction_surjective n) f using 1 <;>
    congr 1 <;> exact Subsingleton.elim _ _

theorem last_parts_add (n : ℕ) (f : G (n+1) → ℝ) :
    lastOld n f+lastNew n f=f := by
  ext x
  simp only [lastNew,Pi.add_apply,Pi.sub_apply]
  ring

theorem lastNew_average_zero (n : ℕ) (f : G (n+1) → ℝ) :
    lastOld n (lastNew n f)=0 := averageRight_remainder (lastReduction n).ker f

theorem lastNew_sum_zero (n : ℕ) (f : G (n+1) → ℝ) :
    (∑ x,lastNew n f x)=0 := sum_remainder (lastReduction n).ker f

theorem lastOld_sum (n : ℕ) (f : G (n+1) → ℝ) :
    (∑ x,lastOld n f x)=∑ x,f x := sum_averageRight (lastReduction n).ker f

/-- A genuine new function already has zero global mean; this is derived. -/
theorem lastOld_zero_sum (n : ℕ) (f : G (n+1) → ℝ) (hf : lastOld n f=0) :
    (∑ x,f x)=0 := by
  have hh := lastOld_sum n f
  rw [hf] at hh
  simpa only [Pi.zero_apply,Finset.sum_const_zero] using hh.symm

theorem lastDescended_sum_zero (n : ℕ) (f : G (n+1) → ℝ) (hf : (∑ x,f x)=0) :
    (∑ y,lastDescended n f y)=0 :=
  sum_descended_zero (lastReduction n) (lastReduction_surjective n) f hf

theorem last_parts_orthogonal (n : ℕ) (f : G (n+1) → ℝ) :
    pair (lastOld n f) (lastNew n f)=0 :=
  pair_averageRight_remainder (lastReduction n).ker f

theorem last_norm_split (n : ℕ) (f : G (n+1) → ℝ) :
    normSq f=normSq (lastOld n f)+normSq (lastNew n f) :=
  normSq_split (lastReduction n).ker f

theorem last_energy_split (n : ℕ) (f : G (n+1) → ℝ) :
    energy (reducedList (n+1)) f=energy (reducedList (n+1)) (lastOld n f)+
      energy (reducedList (n+1)) (lastNew n f) :=
  energy_split (lastReduction n).ker (reducedList (n+1)) f

/-- Probability normalization removes the actual kernel cardinal exactly. -/
theorem lastOld_norm_descended (n : ℕ) (f : G (n+1) → ℝ) :
    normSq (lastOld n f)=normSq (lastDescended n f) := by
  have h := normSq_pullback (lastReduction n) (lastReduction_surjective n) (lastDescended n f)
  rw [lastDescended_pullback] at h
  exact h

theorem lastOld_energy_descended (n : ℕ) (f : G (n+1) → ℝ) :
    energy (reducedList (n+1)) (lastOld n f)=energy (reducedList n) (lastDescended n f) := by
  have h := energy_pullback (lastReduction n) (lastReduction_surjective n)
    (reducedList (n+1)) (lastDescended n f)
  rw [lastDescended_pullback,last_reducedList_map] at h
  exact h

theorem actual_quotient_norm_split (n : ℕ) (f : G (n+1) → ℝ) :
    normSq f=normSq (lastDescended n f)+normSq (lastNew n f) := by
  rw [last_norm_split,lastOld_norm_descended]

theorem actual_quotient_energy_split (n : ℕ) (f : G (n+1) → ℝ) :
    energy (reducedList (n+1)) f=energy (reducedList n) (lastDescended n f)+
      energy (reducedList (n+1)) (lastNew n f) := by
  rw [last_energy_split,lastOld_energy_descended]

/-- Exact probability mean, with no last-kernel cardinal loss. -/
theorem lastDescended_mean (n : ℕ) (f : G (n+1) → ℝ) :
    (∑ x, f x) / (Fintype.card (G (n+1)) : ℝ) =
      (∑ y, lastDescended n f y) / (Fintype.card (G n) : ℝ) := by
  have hs := congrArg (fun h : G (n+1) → ℝ => ∑ x, h x)
    (lastDescended_pullback n f)
  simp only [Function.comp_apply] at hs
  have hsum := sum_pullback (lastReduction n) (lastReduction_surjective n)
    (lastDescended n f)
  rw [hs, lastOld_sum] at hsum
  rw [hsum, card_quotient_kernel (lastReduction n) (lastReduction_surjective n)]
  simp only [Nat.cast_mul]
  rw [mul_comm (Fintype.card (G n) : ℝ)]
  refine mul_div_mul_left _ _ ?_
  norm_cast
  have hcard (inst : Fintype ↥((lastReduction n).ker)) :
      @Fintype.card ↥((lastReduction n).ker) inst ≠ 0 :=
    @Fintype.card_ne_zero ↥((lastReduction n).ker) inst ⟨1⟩
  exact hcard _

/-- Orthogonality also holds for the probability-normalized pairing. -/
theorem last_parts_normalized_orthogonal (n : ℕ) (f : G (n+1) → ℝ) :
    pair (lastOld n f) (lastNew n f) / (Fintype.card (G (n+1)) : ℝ) = 0 := by
  rw [last_parts_orthogonal, zero_div]

/-- Honest intermediate induction: the SAME g survives each quotient step.
The finite prefix is discharged internally in the next theorem. -/
theorem poincare_of_prefix_and_last_new (M : ℕ) (g : ℝ)
    (hprefix : ∀ n, n ≤ M → PoincareAt n g)
    (hnew : ∀ n, M ≤ n → ∀ f : G (n+1) → ℝ, lastOld n f=0 →
      g*normSq f ≤ energy (reducedList (n+1)) f) :
    ∀ n, PoincareAt n g := by
  intro n
  induction n with
  | zero => exact hprefix 0 (Nat.zero_le M)
  | succ n ih =>
    by_cases hn : n < M
    · exact hprefix (n+1) (by omega)
    · apply poincare_from_quotient_and_new (lastReduction n) (lastReduction_surjective n)
        (reducedList (n+1)) g
      · intro f hf
        simpa only [last_reducedList_map] using ih f hf
      · intro f hf hav
        apply hnew n (by omega) f
        unfold lastOld
        convert hav using 1 <;> congr 1 <;> exact Subsingleton.elim _ _

/-- Actual finite-prefix + new-tail reduction, with one positive constant chosen
BEFORE all levels. The output constant is min(prefixGap,g), never a product of
level-dependent losses. Existence of hnew is not asserted. -/
theorem uniform_poincare_of_last_new_tail (M : ℕ) (g : ℝ) (hg : 0 < g)
    (hnew : ∀ n, M ≤ n → ∀ f : G (n+1) → ℝ, lastOld n f=0 →
      g*normSq f ≤ energy (reducedList (n+1)) f) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ g ∧ ∀ n, PoincareAt n delta := by
  obtain ⟨p,hp,hprefix⟩ := actual_finite_prefix_gap (M+1)
  refine ⟨min p g,lt_min hp hg,min_le_right p g,?_⟩
  apply poincare_of_prefix_and_last_new M (min p g)
  · intro n hn
    exact poincareAt_mono (min_le_left p g) (hprefix n (by omega))
  · intro n hn f hf
    exact (mul_le_mul_of_nonneg_right (min_le_right p g) (normSq_nonneg f)).trans
      (hnew n hn f hf)

/-- In particular, a uniform estimate on every positive-level new space is
sufficient. The level-zero actual finite group is treated by the proved prefix. -/
theorem uniform_poincare_of_last_new (g : ℝ) (hg : 0 < g)
    (hnew : ∀ n, ∀ f : G (n+1) → ℝ, lastOld n f=0 →
      g*normSq f ≤ energy (reducedList (n+1)) f) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ g ∧ ∀ n, PoincareAt n delta :=
  uniform_poincare_of_last_new_tail 0 g hg (fun n _ => hnew n)

/-- The true last-kernel projection preserves actual central-even functions. -/
theorem lastOld_even (n : ℕ) (f : G (n+1) → ℝ) (hf : ∀ x,f (-x)=f x) :
    ∀ x,lastOld n f (-x)=lastOld n f x := by
  intro x
  simp only [lastOld,averageRight,neg_mul,hf]

theorem lastNew_even (n : ℕ) (f : G (n+1) → ℝ) (hf : ∀ x,f (-x)=f x) :
    ∀ x,lastNew n f (-x)=lastNew n f x := by
  intro x
  change f (-x)-lastOld n f (-x)=f x-lastOld n f x
  rw [hf,lastOld_even n f hf x]

/-- Quotient descent also preserves evenness, using genuine reduction of -I. -/
theorem lastDescended_even (n : ℕ) (f : G (n+1) → ℝ) (hf : ∀ x,f (-x)=f x) :
    ∀ y,lastDescended n f (-y)=lastDescended n f y := by
  intro y
  obtain ⟨x,rfl⟩ := lastReduction_surjective n y
  have hminus := congrFun (lastDescended_pullback n f) (-x)
  have hplus := congrFun (lastDescended_pullback n f) x
  simp only [Function.comp_apply,lastReduction_neg] at hminus
  simp only [Function.comp_apply] at hplus
  exact hminus.trans ((lastOld_even n f hf x).trans hplus.symm)

/-- Averaging commutes with the proved central parity decomposition. -/
theorem lastOld_ambientEven (n : ℕ) (f : G (n+1) → ℝ) :
    lastOld n (ambientEven (n+1) f)=ambientEven (n+1) (lastOld n f) := by
  ext x
  simp only [lastOld,averageRight,ambientEven_apply,neg_mul]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  ring

theorem lastOld_ambientOdd (n : ℕ) (f : G (n+1) → ℝ) :
    lastOld n (ambientOdd (n+1) f)=ambientOdd (n+1) (lastOld n f) := by
  ext x
  simp only [lastOld,averageRight,ambientOdd_apply,neg_mul]
  rw [← Finset.sum_div,Finset.sum_sub_distrib]
  ring

theorem ambientEven_new (n : ℕ) (f : G (n+1) → ℝ) (hf : lastOld n f=0) :
    lastOld n (ambientEven (n+1) f)=0 := by
  rw [lastOld_ambientEven,hf]
  ext x
  simp only [ambientEven_apply,Pi.zero_apply,add_zero,zero_div]

theorem ambientOdd_new (n : ℕ) (f : G (n+1) → ℝ) (hf : lastOld n f=0) :
    lastOld n (ambientOdd (n+1) f)=0 := by
  rw [lastOld_ambientOdd,hf]
  ext x
  simp only [ambientOdd_apply,Pi.zero_apply,sub_zero,zero_div]

/-- Only the central-even part of the ACTUAL new space remains analytic.
The mean-zero condition follows from the kernel average; odd2/5 is derived. -/
theorem last_new_poincare_of_even (n : ℕ) (g : ℝ)
    (heven : ∀ f : G (n+1) → ℝ, (∀ x,f (-x)=f x) → (∑ x,f x)=0 →
      lastOld n f=0 → g*normSq f ≤ energy (reducedList (n+1)) f)
    (f : G (n+1) → ℝ) (hf : lastOld n f=0) :
    min g (2/5)*normSq f ≤ energy (reducedList (n+1)) f := by
  have hmean := lastOld_zero_sum n f hf
  have hEmean : (∑ x,ambientEven (n+1) f x)=0 := by rw [ambientEven_sum,hmean]
  have hE := heven (ambientEven (n+1) f) (ambientEven_neg (n+1) f) hEmean
    (ambientEven_new n f hf)
  have hO := ambient_odd_gap (n+1) (ambientOdd (n+1) f) (ambientOdd_neg (n+1) f)
  have hnorm := ambient_parts_norm (n+1) f
  have henergy := ambient_parts_energy (n+1) f
  have hEbound := mul_le_mul_of_nonneg_right (min_le_left g (2/5)) (normSq_nonneg (ambientEven (n+1) f))
  have hObound := mul_le_mul_of_nonneg_right (min_le_right g (2/5)) (normSq_nonneg (ambientOdd (n+1) f))
  rw [← hnorm,mul_add]
  exact (add_le_add (hEbound.trans hE) (hObound.trans hO)).trans_eq henergy

/-- Final HONEST CONDITIONAL reduction. One estimate g>0 on central-even,
mean-zero, actual last-kernel-average-zero functions in the tail implies a
uniform actual five-occurrence Poincare gap on ALL levels/functions.
No existence assertion for that remaining analytic estimate is made. -/
theorem uniform_poincare_of_even_last_new_tail (M : ℕ) (g : ℝ) (hg : 0 < g)
    (heven : ∀ n, M ≤ n → ∀ f : G (n+1) → ℝ, (∀ x,f (-x)=f x) →
      (∑ x,f x)=0 → lastOld n f=0 → g*normSq f ≤ energy (reducedList (n+1)) f) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ g ∧ delta ≤ (2/5 : ℝ) ∧ ∀ n, PoincareAt n delta := by
  obtain ⟨delta,hdelta,hsmall,hall⟩ := uniform_poincare_of_last_new_tail M (min g (2/5))
    (lt_min hg (by norm_num)) (fun n hn => last_new_poincare_of_even n g (heven n hn))
  exact ⟨delta,hdelta,hsmall.trans (min_le_left g (2/5)),hsmall.trans (min_le_right g (2/5)),hall⟩

/-- The finite prefix and the exact common constant are exposed explicitly.
The same g is used at every induction step; the tail starts at level M+1. -/
theorem uniform_poincare_of_even_last_new_tail_explicit
    (M : ℕ) (g : ℝ) (hg : 0 < g)
    (heven : ∀ n, M ≤ n → ∀ f : G (n+1) → ℝ, (∀ x, f (-x)=f x) →
      (∑ x, f x)=0 → lastOld n f=0 → g*normSq f ≤ energy (reducedList (n+1)) f) :
    ∃ p : ℝ, 0 < p ∧ (∀ n, n ≤ M → PoincareAt n p) ∧
      0 < min p (min g (2/5)) ∧ ∀ n, PoincareAt n (min p (min g (2/5))) := by
  obtain ⟨p, hp, hprefix⟩ := actual_finite_prefix_gap (M+1)
  refine ⟨p, hp, (fun n hn => hprefix n (by omega)),
    lt_min hp (lt_min hg (by norm_num)), ?_⟩
  apply poincare_of_prefix_and_last_new M (min p (min g (2/5)))
  · intro n hn
    exact poincareAt_mono (min_le_left p _) (hprefix n (by omega))
  · intro n hn f hf
    exact (mul_le_mul_of_nonneg_right (min_le_right p _) (normSq_nonneg f)).trans
      (last_new_poincare_of_even n g (heven n hn) f hf)

/-- The same reduction when every positive level is included in the new-space
hypothesis. There is still no assertion that the hypothesis has been proved. -/
theorem uniform_poincare_of_even_last_new (g : ℝ) (hg : 0 < g)
    (heven : ∀ n, ∀ f : G (n+1) → ℝ, (∀ x,f (-x)=f x) →
      (∑ x,f x)=0 → lastOld n f=0 → g*normSq f ≤ energy (reducedList (n+1)) f) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ g ∧ delta ≤ (2/5 : ℝ) ∧ ∀ n, PoincareAt n delta :=
  uniform_poincare_of_even_last_new_tail 0 g hg (fun n _ => heven n)

end
end KernelAveraging20261016.ActualTowerProjection
