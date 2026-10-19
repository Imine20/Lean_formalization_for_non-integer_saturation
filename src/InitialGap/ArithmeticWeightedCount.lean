import InitialGap.ArithmeticDensityPower

namespace InitialGap.ArithmeticPrincipalCount20261016
open Density20261016
noncomputable section

/-- Genuine maximum absolute entry height of the integral matrix. -/
def entryHeight (x : IntegralTuple) : ℤ :=
  max |x.1| (max |x.2.1| (max |x.2.2.1| |x.2.2.2|))

theorem matrixBox_height_le {N R : ℤ} {x : IntegralTuple} (hx : x∈matrixBox N R) :
    entryHeight x≤R := by
  obtain ⟨hb,_⟩ := Finset.mem_filter.mp hx
  simpa only [entryHeight,max_le_iff,abs_le,Finset.mem_product,Finset.mem_Icc] using hb

theorem matrixBox_change_height {N R Q : ℤ} {x : IntegralTuple}
    (hx : x∈matrixBox N R) (hh : entryHeight x≤Q) : x∈matrixBox N Q := by
  obtain ⟨_,hp⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨?_,hp⟩
  simpa only [entryHeight,max_le_iff,abs_le,Finset.mem_product,Finset.mem_Icc] using hh

theorem nonidentityBox_change_height {N R Q : ℤ} {x : IntegralTuple}
    (hx : x∈nonidentityBox N R) (hh : entryHeight x≤Q) : x∈nonidentityBox N Q := by
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  exact Finset.mem_erase.mpr ⟨hne,matrixBox_change_height hx hh⟩

theorem nonidentityBox_mono {N R Q : ℤ} (h : R≤Q) :
    nonidentityBox N R⊆nonidentityBox N Q := by
  intro x hx
  exact nonidentityBox_change_height hx ((matrixBox_height_le (Finset.mem_erase.mp hx).2).trans h)

theorem entryHeight_at_least_level {N R : ℤ} (hN : 3≤N)
    {x : IntegralTuple} (hx : x∈nonidentityBox N R) : N≤entryHeight x := by
  exact nonidentity_height_at_least_level hN x
    (nonidentityBox_change_height hx le_rfl)

/-- The sum is over distinct integral matrices, not over words in an alphabet. -/
def reciprocalHeightMass (N R : ℤ) : ℝ :=
  ∑ x∈nonidentityBox N R, (entryHeight x:ℝ)⁻¹

/-- A finite, explicit dyadic majorant; every cutoff is an actual congruence matrix box. -/
def dyadicReciprocalMajorant (N : ℤ) (J : ℕ) : ℝ :=
  ∑ j∈Finset.range (J+1), 2/(2:ℝ)^j*((nonidentityBox N ((2:ℤ)^j)).card:ℝ)

theorem reciprocal_le_dyadic_pointwise {N : ℤ} (hN : 3≤N) (J : ℕ)
    {x : IntegralTuple} (hx : x∈nonidentityBox N ((2:ℤ)^J)) :
    (entryHeight x:ℝ)⁻¹ ≤ ∑ j∈Finset.range (J+1),
      if x∈nonidentityBox N ((2:ℤ)^j) then 2/(2:ℝ)^j else 0 := by
  classical
  have hex : ∃j:ℕ, x∈nonidentityBox N ((2:ℤ)^j) := ⟨J,hx⟩
  let j := Nat.find hex
  have hjmem : x∈nonidentityBox N ((2:ℤ)^j) := Nat.find_spec hex
  have hjJ : j≤J := Nat.find_min' hex hx
  have hjpos : 0<j := by
    by_contra hn
    have hj0 : j=0 := by omega
    have hh := entryHeight_at_least_level hN hx
    have hu := matrixBox_height_le (Finset.mem_erase.mp hjmem).2
    simp only [hj0,pow_zero] at hu
    omega
  have hnot : x∉nonidentityBox N ((2:ℤ)^(j-1)) := Nat.find_min hex (by dsimp [j] at *; omega)
  have hprev : (2:ℤ)^(j-1)<entryHeight x := by
    by_contra hn
    exact hnot (nonidentityBox_change_height hx (by omega))
  have hstep : (2:ℤ)^j<2*entryHeight x := by
    have he : j=(j-1)+1 := by omega
    rw [he,pow_succ]
    linarith
  have hH : 0<(entryHeight x:ℝ) := by
    exact_mod_cast (show 0<entryHeight x from lt_of_lt_of_le (by omega) (entryHeight_at_least_level hN hx))
  have hstepR : (2:ℝ)^j≤2*(entryHeight x:ℝ) := by
    exact_mod_cast hstep.le
  have hp : 0<(2:ℝ)^j := by positivity
  have hle : (entryHeight x:ℝ)⁻¹≤2/(2:ℝ)^j := by
    rw [inv_eq_one_div,div_le_div_iff₀ hH hp]
    simpa using hstepR
  apply hle.trans
  have hsingle := Finset.single_le_sum
    (f:=fun k:ℕ => if x∈nonidentityBox N ((2:ℤ)^k) then 2/(2:ℝ)^k else 0)
    (s:=Finset.range (J+1)) (a:=j)
    (fun k hk => by dsimp only; split_ifs <;> positivity) (Finset.mem_range.mpr (by omega))
  simpa only [if_pos hjmem] using hsingle

theorem reciprocalHeightMass_le_dyadic (N : ℤ) (hN : 3≤N) (J : ℕ) :
    reciprocalHeightMass N ((2:ℤ)^J)≤dyadicReciprocalMajorant N J := by
  classical
  unfold reciprocalHeightMass dyadicReciprocalMajorant
  calc
    _ ≤ ∑ x∈nonidentityBox N ((2:ℤ)^J), ∑ j∈Finset.range (J+1),
        if x∈nonidentityBox N ((2:ℤ)^j) then 2/(2:ℝ)^j else 0 :=
      Finset.sum_le_sum (fun x hx => reciprocal_le_dyadic_pointwise hN J hx)
    _ = ∑ j∈Finset.range (J+1), ∑ x∈nonidentityBox N ((2:ℤ)^J),
        if x∈nonidentityBox N ((2:ℤ)^j) then 2/(2:ℝ)^j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hsub : nonidentityBox N ((2:ℤ)^j)⊆nonidentityBox N ((2:ℤ)^J) :=
        nonidentityBox_mono (pow_le_pow_right₀ (by norm_num) (by have hh := Finset.mem_range.mp hj; omega))
      have hfilter : (nonidentityBox N ((2:ℤ)^J)).filter
          (fun x => x∈nonidentityBox N ((2:ℤ)^j))=nonidentityBox N ((2:ℤ)^j) := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hsub h,h⟩⟩
      rw [← Finset.sum_filter,hfilter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

theorem geometric_prefix_bound {a : ℝ} (ha : 1<a) (J : ℕ) :
    (∑ j∈Finset.range (J+1), a^j) ≤ a/(a-1)*a^J := by
  rw [geom_sum_eq (ne_of_gt ha),pow_succ]
  have hden : 0<a-1 := by linarith
  apply (div_le_iff₀ hden).mpr
  field_simp
  nlinarith

/-- Actual weighted arithmetic input with a cutoff-independent constant.
No kernel, spectral, representation, or return-word certificate is assumed. -/
theorem reciprocalHeightMass_uniform_dyadic_bound (ε : ℝ) (hε : 0<ε) :
    ∃ B : ℝ, 0<B ∧ ∀ N:ℤ, 3≤N → ∀J:ℕ,
      reciprocalHeightMass N ((2:ℤ)^J) ≤
        B*((2:ℝ)^J)^ε*((2:ℝ)^J/(N:ℝ)^3+1/(N:ℝ)) := by
  obtain ⟨K,hK,hcount⟩ := nonidentityBox_uniform_power_count ε hε
  let a : ℝ := (2:ℝ)^ε
  have ha : 1<a := Real.one_lt_rpow (by norm_num) hε
  let b : ℝ := 2*a
  have hb : 1<b := by dsimp [b]; linarith
  let c : ℝ := b/(b-1)+a/(a-1)
  have hapos : 0<a/(a-1) := div_pos (by linarith) (by linarith)
  have hbpos : 0<b/(b-1) := div_pos (by linarith) (by linarith)
  have hca : a/(a-1)≤c := by dsimp [c]; linarith
  have hcb : b/(b-1)≤c := by dsimp [c]; linarith
  have hc : 0<c := by dsimp [c]; linarith
  refine ⟨2*K*c,by positivity,?_⟩
  intro N hN J
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hjcount (j:ℕ) : ((nonidentityBox N ((2:ℤ)^j)).card:ℝ)≤
      K*((2:ℝ)^j)^ε*((2:ℝ)^(2*j)/(N:ℝ)^3+(2:ℝ)^j/(N:ℝ)) := by
    have h := hcount N ((2:ℤ)^j) hN (one_le_pow₀ (by norm_num))
    push_cast at h
    simpa only [← pow_mul,mul_comm 2 j] using h
  have hterm (j:ℕ) : 2/(2:ℝ)^j*((nonidentityBox N ((2:ℤ)^j)).card:ℝ)≤
      2*K*(b^j/(N:ℝ)^3+a^j/(N:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left (hjcount j) (by positivity)).trans_eq
    rw [← Real.rpow_pow_comm (by norm_num : 0≤(2:ℝ)) ε j]
    dsimp [a,b]
    rw [mul_pow]
    field_simp
    ring
  have hgeomA : (∑j∈Finset.range (J+1),a^j)≤c*a^J :=
    (geometric_prefix_bound ha J).trans (mul_le_mul_of_nonneg_right hca (by positivity))
  have hgeomB : (∑j∈Finset.range (J+1),b^j)≤c*b^J :=
    (geometric_prefix_bound hb J).trans (mul_le_mul_of_nonneg_right hcb (by positivity))
  calc
    _ ≤ dyadicReciprocalMajorant N J := reciprocalHeightMass_le_dyadic N hN J
    _ ≤ ∑j∈Finset.range (J+1),2*K*(b^j/(N:ℝ)^3+a^j/(N:ℝ)) := Finset.sum_le_sum (fun j hj => hterm j)
    _ = 2*K*((∑j∈Finset.range (J+1),b^j)/(N:ℝ)^3+
        (∑j∈Finset.range (J+1),a^j)/(N:ℝ)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_div,Finset.sum_div]
    _ ≤ 2*K*(c*b^J/(N:ℝ)^3+c*a^J/(N:ℝ)) := by gcongr
    _ = _ := by
      dsimp [b,a]
      rw [mul_pow,Real.rpow_pow_comm (by norm_num : 0≤(2:ℝ)) ε J]
      ring

theorem reciprocalHeightMass_mono {N R Q : ℤ} (h : R≤Q) :
    reciprocalHeightMass N R≤reciprocalHeightMass N Q := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (nonidentityBox_mono h)
  intro x hx hn
  apply inv_nonneg.mpr
  exact_mod_cast ((abs_nonneg x.1).trans (le_max_left |x.1| _))

/-- The true all-integer-cutoff weighted count, uniform in BOTH level and cutoff. -/
theorem reciprocalHeightMass_uniform_bound (ε : ℝ) (hε : 0<ε) :
    ∃ B : ℝ, 0<B ∧ ∀ N R:ℤ, 3≤N → 1≤R →
      reciprocalHeightMass N R ≤
        B*(R:ℝ)^ε*((R:ℝ)/(N:ℝ)^3+1/(N:ℝ)) := by
  obtain ⟨B,hB,hdyad⟩ := reciprocalHeightMass_uniform_dyadic_bound ε hε
  refine ⟨2*B*(2:ℝ)^ε,by positivity,?_⟩
  intro N R hN hR
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hRr : 1≤(R:ℝ) := by exact_mod_cast hR
  obtain ⟨j,hbelow,habove⟩ := exists_nat_pow_near hRr (by norm_num : 1<(2:ℝ))
  have hcut : R≤(2:ℤ)^(j+1) := by exact_mod_cast habove.le
  have hcutUpper : (2:ℝ)^(j+1)≤2*(R:ℝ) := by rw [pow_succ]; linarith
  have hpow : ((2:ℝ)^(j+1))^ε≤(2:ℝ)^ε*(R:ℝ)^ε := by
    calc
      _ ≤ (2*(R:ℝ))^ε := Real.rpow_le_rpow (by positivity) hcutUpper hε.le
      _ = _ := Real.mul_rpow (by norm_num) (by linarith)
  calc
    _ ≤ reciprocalHeightMass N ((2:ℤ)^(j+1)) := reciprocalHeightMass_mono hcut
    _ ≤ B*((2:ℝ)^(j+1))^ε*((2:ℝ)^(j+1)/(N:ℝ)^3+1/(N:ℝ)) := hdyad N hN (j+1)
    _ ≤ B*((2:ℝ)^ε*(R:ℝ)^ε)*(2*(R:ℝ)/(N:ℝ)^3+1/(N:ℝ)) := by gcongr
    _ ≤ (2*B*(2:ℝ)^ε)*(R:ℝ)^ε*((R:ℝ)/(N:ℝ)^3+1/(N:ℝ)) := by
      have hp : 0<B*(2:ℝ)^ε*(R:ℝ)^ε := by positivity
      have hi : 0≤1/(N:ℝ) := by positivity
      have hprod := mul_nonneg hp.le hi
      ring_nf at hprod ⊢
      nlinarith only [hprod]

end
end InitialGap.ArithmeticPrincipalCount20261016
