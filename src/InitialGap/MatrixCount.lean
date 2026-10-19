import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors

open scoped MatrixGroups
namespace InitialGap.Density20261016

/-- Determinant one improves the trace congruence by a full factor of N. -/
theorem trace_divisibility (N a b c d : ℤ)
    (hdet : a*d-b*c=1) (ha : N ∣ a-1) (hb : N ∣ b)
    (hc : N ∣ c) (hd : N ∣ d-1) : N^2 ∣ a+d-2 := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨y*z-x*w, ?_⟩
  have ha : a = 1+N*x := by omega
  have hd : d = 1+N*w := by omega
  rw [ha, hd, hy, hz] at hdet
  rw [ha, hd]
  nlinarith [hdet]

theorem principal_trace (N : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hg : g ∈ CongruenceSubgroup.Gamma N) :
    (N:ℤ)^2 ∣ g 0 0 + g 1 1 - 2 := by
  obtain ⟨ha,hb,hc,hd⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    exact h
  apply trace_divisibility _ _ _ _ _ hdet
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simpa using sub_eq_zero.mpr ha
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hb
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hc
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simpa using sub_eq_zero.mpr hd

/-- At trace two the determinant equation is a square-product equation. -/
theorem trace_two_product (a b c d : ℤ) (hdet : a*d-b*c=1)
    (ht : a+d=2) : b*c = -(a-1)^2 := by
  have hd : d=2-a := by omega
  rw [hd] at hdet
  nlinarith

/-- Zero product is a separate triangular branch, not a divisor count at zero. -/
theorem zero_product_diagonal (N a b c d : ℤ) (hN : 3 ≤ N)
    (hdet : a*d-b*c=1) (ha : N ∣ a-1) (hbc : b*c=0) :
    a=1 ∧ d=1 ∧ (b=0 ∨ c=0) := by
  have had : a*d=1 := by omega
  have hp := Int.eq_one_or_neg_one_of_mul_eq_one had
  have han : a ≠ -1 := by
    intro h
    subst a
    have : N ∣ (2:ℤ) := by exact dvd_neg.mp (by simpa using ha)
    have := Int.le_of_dvd (by norm_num : (0:ℤ)<2) this
    omega
  have he : a=1 := hp.resolve_right han
  exact ⟨he, by simpa [he] using had, mul_eq_zero.mp hbc⟩

/-- Below the trace spacing only the trace-two branch can occur. -/
theorem short_trace (N t R : ℤ)
    (ht : |t| ≤ 2*R) (hsmall : 2*R+2 < N^2) (hd : N^2 ∣ t-2) :
    t=2 := by
  have hab : |t-2| < N^2 := by
    rw [abs_le] at ht
    rw [abs_lt]
    constructor <;> nlinarith
  have hz : t-2=0 := Int.eq_zero_of_abs_lt_dvd hd hab
  omega

/-- For fixed trace and first diagonal, a nonzero b determines c uniquely. -/
theorem trace_first_injective (t a b c d c' d' : ℤ) (hb : b ≠ 0)
    (ht : a+d=t) (ht' : a+d'=t)
    (hdet : a*d-b*c=1) (hdet' : a*d'-b*c'=1) :
    c=c' ∧ d=d' := by
  have hd : d=d' := by omega
  constructor
  · apply mul_left_cancel₀ hb
    rw [hd] at hdet
    linarith
  · exact hd

/-- Exact trace-first finite count, retaining the divisor factors and all ranges.
The zero-product matrices must be counted separately. -/
theorem finite_trace_first_count
    (S : Finset (ℤ × ℤ × ℤ × ℤ)) (T A B : Finset ℤ)
    (hS : ∀ x ∈ S, x.1*x.2.2.2-x.2.1*x.2.2.1=1 ∧
      x.1+x.2.2.2 ∈ T ∧ x.1 ∈ A ∧ x.2.1 ∈ B ∧ x.2.1 ≠ 0 ∧ x.1*(x.1+x.2.2.2-x.1)-1 ≠ 0) :
    S.card ≤ (((T ×ˢ A) ×ˢ B).filter (fun x =>
      x.2 ≠ 0 ∧ x.2 ∣ x.1.2*(x.1.1-x.1.2)-1 ∧ x.1.2*(x.1.1-x.1.2)-1 ≠ 0)).card := by
  classical
  apply Finset.card_le_card_of_injOn
    (fun x : ℤ × ℤ × ℤ × ℤ => ((x.1+x.2.2.2,x.1),x.2.1))
  · intro x hx
    obtain ⟨hd,ht,ha,hb,hbn,hm⟩ := hS x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht,ha⟩,hb⟩,hbn,?_⟩
    refine ⟨?_,hm⟩
    refine ⟨x.2.2.1, ?_⟩
    nlinarith [hd]
  · intro x hx y hy he
    obtain ⟨hxd,_,_,_,hxb,_⟩ := hS x hx
    obtain ⟨hyd,_,_,_,_,_⟩ := hS y hy
    have ha : x.1=y.1 := congrArg (fun z => z.1.2) he
    have hb : x.2.1=y.2.1 := congrArg Prod.snd he
    have ht : x.1+x.2.2.2=y.1+y.2.2.2 := congrArg (fun z => z.1.1) he
    have hd : x.2.2.2=y.2.2.2 := by omega
    have hc : x.2.2.1=y.2.2.1 := by
      apply mul_left_cancel₀ hxb
      rw [← ha, ← hb, ← hd] at hyd
      linarith
    exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

def traceRange (N R : ℤ) : Finset ℤ :=
  (Finset.Icc (-2*R) (2*R)).filter (fun t => N^2 ∣ t-2)
def diagonalRange (N R : ℤ) : Finset ℤ :=
  (Finset.Icc (-R) R).filter (fun a => N ∣ a-1)
def offDiagonalRange (N R : ℤ) : Finset ℤ :=
  (Finset.Icc (-R) R).filter (fun b => N ∣ b)

/-- Genuine determinant-one principal matrices in an entry box. -/
def matrixBox (N R : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-R) R) ×ˢ ((Finset.Icc (-R) R) ×ˢ
    ((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)))).filter
    (fun x => x.1*x.2.2.2-x.2.1*x.2.2.1=1 ∧
      N ∣ x.1-1 ∧ N ∣ x.2.1 ∧ N ∣ x.2.2.1 ∧ N ∣ x.2.2.2-1)

theorem divisor_sum_identity (T A B : Finset ℤ) :
    (((T ×ˢ A) ×ˢ B).filter (fun x =>
      x.2 ≠ 0 ∧ x.2 ∣ x.1.2*(x.1.1-x.1.2)-1 ∧ x.1.2*(x.1.1-x.1.2)-1 ≠ 0)).card =
    ∑ t ∈ T, ∑ a ∈ A, (B.filter (fun b => b ≠ 0 ∧ b ∣ a*(t-a)-1 ∧ a*(t-a)-1 ≠ 0)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product (T ×ˢ A) B, Finset.sum_product T A]

/-- Uniform finite arithmetic estimate, with divisor counts explicit.
No asymptotic bound for these divisor counts is asserted here. -/
theorem matrixBox_nonzero_count (N R : ℤ) :
    ((matrixBox N R).filter (fun x => x.2.1*x.2.2.1 ≠ 0)).card ≤
    ∑ t ∈ traceRange N R, ∑ a ∈ diagonalRange N R,
      ((offDiagonalRange N R).filter
        (fun b => b ≠ 0 ∧ b ∣ a*(t-a)-1 ∧ a*(t-a)-1 ≠ 0)).card := by
  classical
  rw [← divisor_sum_identity]
  apply finite_trace_first_count
  intro x hx
  obtain ⟨hx,hnz⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx,hdet,hpa,hpb,hpc,hpd⟩ := Finset.mem_filter.mp hx
  obtain ⟨ha,hb⟩ := (Finset.mem_product.mp hx)
  have hb := Finset.mem_product.mp hb
  have hc := Finset.mem_product.mp hb.2
  have ha := Finset.mem_Icc.mp ha
  have hd := Finset.mem_Icc.mp hc.2
  have hb := Finset.mem_Icc.mp hb.1
  have hc := Finset.mem_Icc.mp hc.1
  refine ⟨hdet, ?_, ?_, ?_, (mul_ne_zero_iff.mp hnz).1, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      trace_divisibility N _ _ _ _ hdet hpa hpb hpc hpd⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ha,hpa⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hb,hpb⟩
  · have he : x.1*(x.1+x.2.2.2-x.1)-1 = x.2.1*x.2.2.1 := by nlinarith [hdet]
    rw [he]
    exact hnz

/-- A progression count with exact integer-division endpoints, valid at every scale. -/
theorem progression_count (l u r q : ℤ) (hq : 0 < q) :
    ((Finset.Icc l u).filter (fun x => q ∣ x-r)).card ≤
      ((u-r)/q+1-(l-r)/q).toNat := by
  rw [← Int.card_Icc]
  apply Finset.card_le_card_of_injOn (fun x : ℤ => (x-r)/q)
  · intro x hx
    obtain ⟨hx,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨Int.ediv_le_ediv hq (by omega),
      Int.ediv_le_ediv hq (by omega)⟩
  · intro x hx y hy he
    have hxd := (Finset.mem_filter.mp hx).2
    have hyd := (Finset.mem_filter.mp hy).2
    have hx' := Int.ediv_mul_cancel hxd
    have hy' := Int.ediv_mul_cancel hyd
    change (x-r)/q = (y-r)/q at he
    rw [he] at hx'
    omega

theorem traceRange_count (N R : ℤ) (hN : 0 < N) :
    (traceRange N R).card ≤
    ((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat :=
  progression_count _ _ _ _ (sq_pos_of_pos hN)

theorem diagonalRange_count (N R : ℤ) (hN : 0 < N) :
    (diagonalRange N R).card ≤ ((R-1)/N+1-(-R-1)/N).toNat :=
  progression_count _ _ _ _ hN

theorem offDiagonalRange_count (N R : ℤ) (hN : 0 < N) :
    (offDiagonalRange N R).card ≤ (R/N+1-(-R)/N).toNat := by
  simpa [offDiagonalRange] using progression_count (-R) R 0 N hN

/-- Each nonzero integer product has at most twice the usual divisor count.
This assertion deliberately excludes m=0. -/
theorem signed_divisor_count (B : Finset ℤ) (m : ℤ) (hm : m ≠ 0) :
    (B.filter (fun b => b ≠ 0 ∧ b ∣ m)).card ≤ 2*m.natAbs.divisors.card := by
  classical
  have hh : (B.filter (fun b => b ≠ 0 ∧ b ∣ m)).card ≤
      (m.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun b : ℤ => (b.natAbs,decide (b<0)))
    · intro b hb
      have hd := (Finset.mem_filter.mp hb).2.2
      apply Finset.mem_product.mpr
      exact ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,
        by simpa using hm⟩, Finset.mem_univ _⟩
    · intro b hb c hc he
      have hab : b.natAbs=c.natAbs := congrArg Prod.fst he
      have hs : decide (b<0)=decide (c<0) := congrArg Prod.snd he
      have hs' : (b<0 ↔ c<0) := by simpa using hs
      rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h
      · exact h
      · omega
  simpa [Finset.card_product, Nat.mul_comm] using hh

theorem divisor_count_with_zero (B : Finset ℤ) (m : ℤ) :
    (B.filter (fun b => b ≠ 0 ∧ b ∣ m ∧ m ≠ 0)).card ≤
      2*m.natAbs.divisors.card := by
  by_cases hm : m=0
  · subst m; simp
  · simpa [hm] using signed_divisor_count B m hm

/-- Nonzero-product arithmetic count with genuine natural divisor factors. -/
theorem matrixBox_divisor_bound (N R : ℤ) :
    ((matrixBox N R).filter (fun x => x.2.1*x.2.2.1 ≠ 0)).card ≤
    ∑ t ∈ traceRange N R, ∑ a ∈ diagonalRange N R,
      2*(a*(t-a)-1).natAbs.divisors.card := by
  apply (matrixBox_nonzero_count N R).trans
  apply Finset.sum_le_sum
  intro t ht
  apply Finset.sum_le_sum
  intro a ha
  exact divisor_count_with_zero _ _

/-- The triangular branch has a linear, rather than divisor, bound.
The identity is counted twice on the right, which is harmless. -/
theorem matrixBox_zero_product_count (N R : ℤ) (hN : 3 ≤ N) :
    ((matrixBox N R).filter (fun x => x.2.1*x.2.2.1=0)).card ≤
    2*(offDiagonalRange N R).card := by
  classical
  let B := offDiagonalRange N R
  let U := B.image (fun b : ℤ => ((1,b,0,1) : ℤ × ℤ × ℤ × ℤ))
  let L := B.image (fun c : ℤ => ((1,0,c,1) : ℤ × ℤ × ℤ × ℤ))
  have hsub : ((matrixBox N R).filter (fun x => x.2.1*x.2.2.1=0)) ⊆ U ∪ L := by
    intro x hx
    obtain ⟨hx,hzero⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,hdet,hpa,hpb,hpc,hpd⟩ := Finset.mem_filter.mp hx
    have hbounds := Finset.mem_product.mp hx
    have hbounds' := Finset.mem_product.mp hbounds.2
    have hbounds'' := Finset.mem_product.mp hbounds'.2
    obtain ⟨ha,hd,hb | hc⟩ := zero_product_diagonal N _ _ _ _ hN hdet hpa hzero
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_image.mpr
      refine ⟨x.2.2.1,Finset.mem_filter.mpr ⟨hbounds''.1,hpc⟩,?_⟩
      exact Prod.ext ha.symm (Prod.ext hb.symm (Prod.ext rfl hd.symm))
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_image.mpr
      refine ⟨x.2.1,Finset.mem_filter.mpr ⟨hbounds'.1,hpb⟩,?_⟩
      exact Prod.ext ha.symm (Prod.ext rfl (Prod.ext hc.symm hd.symm))
  calc
    _ ≤ (U ∪ L).card := Finset.card_le_card hsub
    _ ≤ U.card+L.card := Finset.card_union_le _ _
    _ ≤ B.card+B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by change B.card+B.card=2*B.card; omega

theorem matrixBox_total_count (N R : ℤ) (hN : 3 ≤ N) :
    (matrixBox N R).card ≤ 2*(offDiagonalRange N R).card +
    ∑ t ∈ traceRange N R, ∑ a ∈ diagonalRange N R,
      2*(a*(t-a)-1).natAbs.divisors.card := by
  classical
  have hs := Finset.filter_card_add_filter_neg_card_eq_card
    (s := matrixBox N R) (p := fun x => x.2.1*x.2.2.1=0)
  have hz := matrixBox_zero_product_count N R hN
  have hn := matrixBox_divisor_bound N R
  simp only [ne_eq] at hn
  omega

/-- The finite box definition is linked to actual integral principal matrices. -/
theorem principal_in_matrixBox (N : ℕ) (R : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hg : g ∈ CongruenceSubgroup.Gamma N) (hb : ∀ i j, |g i j| ≤ R) :
    (g 0 0,g 0 1,g 1 0,g 1 1) ∈ matrixBox N R := by
  obtain ⟨ha,h01,h10,hd⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hb 0 0)),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hb 0 1)),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hb 1 0)),
    Finset.mem_Icc.mpr (abs_le.mp (hb 1 1))⟩⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h := g.property
    rw [Matrix.det_fin_two] at h
    exact h
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simpa using sub_eq_zero.mpr ha
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h01
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h10
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simpa using sub_eq_zero.mpr hd

/-- Finite, explicit divisor envelope; no divisor asymptotic is hidden in it. -/
def divisorEnvelope (R : ℤ) : ℕ :=
  (Finset.range ((3*R^2+1).toNat+1)).sup (fun n => n.divisors.card)

theorem divisorEnvelope_bound (R t a : ℤ) (hR : 0 ≤ R)
    (ht : |t| ≤ 2*R) (ha : |a| ≤ R) :
    (a*(t-a)-1).natAbs.divisors.card ≤ divisorEnvelope R := by
  have hprod : |a*(t-a)-1| ≤ 3*R^2+1 := by
    calc
      _ ≤ |a*(t-a)|+|1| := abs_sub _ _
      _ = |a| * |t-a|+1 := by rw [abs_mul]; norm_num
      _ ≤ |a| * (|t| + |a|)+1 := by
        gcongr
        exact abs_sub _ _
      _ ≤ 3*R^2+1 := by nlinarith [abs_nonneg a, abs_nonneg t]
  have hn : (a*(t-a)-1).natAbs ≤ (3*R^2+1).toNat := by
    have hh : ((a*(t-a)-1).natAbs : ℤ) ≤ 3*R^2+1 := by
      simpa only [Int.natCast_natAbs] using hprod
    omega
  apply Finset.le_sup (f := fun n : ℕ => n.divisors.card)
  exact Finset.mem_range.mpr (by omega)

/-- All scale dependence and constants are explicit; the remaining arithmetic
asymptotic is precisely the growth rate of divisorEnvelope. -/
theorem matrixBox_uniform_envelope (N R : ℤ) (hN : 3 ≤ N) (hR : 0 ≤ R) :
    (matrixBox N R).card ≤
      2*(R/N+1-(-R)/N).toNat +
      ((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat *
      ((R-1)/N+1-(-R-1)/N).toNat * (2*divisorEnvelope R) := by
  have hN' : 0 < N := by omega
  have hsum : (∑ t ∈ traceRange N R, ∑ a ∈ diagonalRange N R,
      2*(a*(t-a)-1).natAbs.divisors.card) ≤
      (traceRange N R).card*(diagonalRange N R).card*(2*divisorEnvelope R) := by
    calc
      _ ≤ ∑ t ∈ traceRange N R, ∑ a ∈ diagonalRange N R,
          2*divisorEnvelope R := by
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro a ha
        apply Nat.mul_le_mul_left
        apply divisorEnvelope_bound R t a hR
        · have ht := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
          rw [abs_le]; constructor <;> omega
        · exact abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1)
      _ = _ := by simp [Nat.mul_assoc]
  apply (matrixBox_total_count N R hN).trans
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left 2 (offDiagonalRange_count N R hN')
  · apply hsum.trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (traceRange_count N R hN') (diagonalRange_count N R hN'))

end InitialGap.Density20261016
