import InitialGap.DivisorGrowth

namespace InitialGap.ArithmeticPrincipalCount20261016
open Density20261016
noncomputable section

abbrev IntegralTuple := ℤ × ℤ × ℤ × ℤ

def nonidentityBox (N R : ℤ) : Finset IntegralTuple :=
  (matrixBox N R).erase (1,0,0,1)

/-- The N>=3 restriction is essential: -I is excluded only at these levels. -/
theorem small_principal_tuple {N R : ℤ} (hN : 3≤N) (hsmall : R<N)
    (x : IntegralTuple) (hx : x∈matrixBox N R) : x=(1,0,0,1) := by
  rcases x with ⟨a,b,c,d⟩
  obtain ⟨hbounds,hdet,ha,hb,hc,hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨haB,hrest⟩ := Finset.mem_product.mp hbounds
  obtain ⟨hbB,hrest⟩ := Finset.mem_product.mp hrest
  obtain ⟨hcB,hdB⟩ := Finset.mem_product.mp hrest
  have hb0 : b=0 := Int.eq_zero_of_abs_lt_dvd hb
    ((abs_le.mpr (Finset.mem_Icc.mp hbB)).trans_lt hsmall)
  have hc0 : c=0 := Int.eq_zero_of_abs_lt_dvd hc
    ((abs_le.mpr (Finset.mem_Icc.mp hcB)).trans_lt hsmall)
  obtain ⟨ha1,hd1,_⟩ := zero_product_diagonal N a b c d hN hdet ha (by simp [hb0])
  exact Prod.ext ha1 (Prod.ext hb0 (Prod.ext hc0 hd1))

theorem nonidentityBox_empty_of_small {N R : ℤ} (hN : 3≤N) (hsmall : R<N) :
    nonidentityBox N R=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  exact hne (small_principal_tuple hN hsmall x hx)

theorem nonidentityBox_card_zero_of_small {N R : ℤ} (hN : 3≤N) (hsmall : R<N) :
    (nonidentityBox N R).card=0 := by
  rw [nonidentityBox_empty_of_small hN hsmall]
  rfl

theorem identity_mem_matrixBox (N R : ℤ) (hR : 1≤R) :
    ((1,0,0,1):IntegralTuple)∈matrixBox N R := by
  apply Finset.mem_filter.mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Finset.mem_product,Finset.mem_Icc]
    omega
  all_goals norm_num

theorem nonidentityBox_card_add_one (N R : ℤ) (hR : 1≤R) :
    (nonidentityBox N R).card+1=(matrixBox N R).card := by
  exact Finset.card_erase_add_one (identity_mem_matrixBox N R hR)

theorem nonidentity_height_at_least_level {N R : ℤ} (hN : 3≤N)
    (x : IntegralTuple) (hx : x∈nonidentityBox N R) : N≤R := by
  by_contra hn
  have hsmall : R<N := by omega
  rw [nonidentityBox_empty_of_small hN hsmall] at hx
  exact Finset.notMem_empty x hx

/-- A concrete obstruction to replacing N>=3 by N>=2. -/
theorem level_two_minus_identity : ((-1,0,0,-1):IntegralTuple)∈nonidentityBox 2 1 := by
  decide

/-- Real upper bound for the exact Euclidean-division progression window. -/
theorem division_window_bound (l u r q : ℤ) (hlu : l≤u) (hq : 0<q) :
    (((u-r)/q+1-(l-r)/q).toNat:ℝ) ≤ ((u:ℝ)-l)/q+2 := by
  have hmono := Int.ediv_le_ediv hq (show l-r≤u-r by omega)
  have hd : 0≤(u-r)/q+1-(l-r)/q := by omega
  have hu := Int.ediv_mul_le (u-r) (ne_of_gt hq)
  have hl := Int.lt_ediv_add_one_mul_self (l-r) hq
  have hmul : ((u-r)/q+1-(l-r)/q)*q≤u-l+2*q := by nlinarith
  have hi : ((((u-r)/q+1-(l-r)/q).toNat:ℤ))*q≤u-l+2*q := by
    rw [Int.toNat_of_nonneg hd]
    exact hmul
  have hiR : (((u-r)/q+1-(l-r)/q).toNat:ℝ)*(q:ℝ)≤(u:ℝ)-l+2*q := by
    exact_mod_cast hi
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ ((u:ℝ)-l+2*q)/q := (le_div_iff₀ hqR).mpr hiR
    _ = ((u:ℝ)-l)/q+2 := by field_simp

theorem off_window_bound (N R : ℤ) (hN : 0<N) (hR : 0≤R) :
    ((R/N+1-(-R)/N).toNat:ℝ) ≤ 2*(R:ℝ)/N+2 := by
  have h := division_window_bound (-R) R 0 N (by omega) hN
  simp only [sub_zero] at h
  convert h using 1
  push_cast
  ring

theorem diagonal_window_bound (N R : ℤ) (hN : 0<N) (hR : 0≤R) :
    (((R-1)/N+1-(-R-1)/N).toNat:ℝ) ≤ 2*(R:ℝ)/N+2 := by
  have h := division_window_bound (-R) R 1 N (by omega) hN
  convert h using 1
  push_cast
  ring

theorem trace_window_bound (N R : ℤ) (hN : 0<N) (hR : 0≤R) :
    (((2*R-2)/N^2+1-(-2*R-2)/N^2).toNat:ℝ) ≤ 4*(R:ℝ)/(N:ℝ)^2+2 := by
  have h := division_window_bound (-2*R) (2*R) 2 (N^2) (by omega) (sq_pos_of_pos hN)
  convert h using 1
  push_cast
  ring

end
end InitialGap.ArithmeticPrincipalCount20261016