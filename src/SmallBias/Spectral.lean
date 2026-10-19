import SmallBias.Basic
open scoped BigOperators
namespace SmallBias
noncomputable def fourier {n : ℕ} (f : Bits n → ℝ) (u : Bits n) : ℝ :=
  ∑ x, chi u x * f x

lemma kernel {n : ℕ} (x y : Bits n) :
    ∑ u, chi u x * chi u y = if x=y then (Fintype.card (Bits n) : ℝ) else 0 := by
  simp_rw [show ∀ u, chi u x = chi x u from fun u => chi_symm u x,
    show ∀ u, chi u y = chi y u from fun u => chi_symm u y]
  exact orthogonality x y

lemma parseval_bilinear {n : ℕ} (f g : Bits n → ℝ) :
    ∑ u, fourier f u * fourier g u =
      (Fintype.card (Bits n) : ℝ) * ∑ x, f x * g x := by
  classical
  unfold fourier
  calc
    _ = ∑ u, ∑ x, ∑ y, (f x * g y) * (chi u x * chi u y) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ∑ x, ∑ y, (f x * g y) * (∑ u, chi u x * chi u y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [kernel]
      simp [mul_ite, Finset.mul_sum, mul_comm]

lemma fourier_inversion {n : ℕ} (f : Bits n → ℝ) (x : Bits n) :
    ∑ u, chi u x * fourier f u = (Fintype.card (Bits n) : ℝ) * f x := by
  classical
  unfold fourier
  calc
    _ = ∑ y, f y * (∑ u, chi u x * chi u y) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by simp_rw [kernel]; simp [mul_ite, mul_comm]

lemma fourier_inversion_normalized {n : ℕ} (f : Bits n → ℝ) (x : Bits n) :
    f x = (∑ u, chi u x * fourier f u) / (Fintype.card (Bits n) : ℝ) := by
  rw [fourier_inversion, mul_div_cancel_left₀]
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Bits n) ≠ 0)

lemma parseval {n : ℕ} (f : Bits n → ℝ) :
    ∑ u, (fourier f u)^2 = (Fintype.card (Bits n) : ℝ) * ∑ x, (f x)^2 := by
  simpa only [pow_two] using parseval_bilinear f f

noncomputable def cayley {n N : ℕ} (a : Fin N → Bits n) (f : Bits n → ℝ) (x : Bits n) : ℝ :=
  (∑ i, f (x+a i)) / N
noncomputable def biasSum {n N : ℕ} (a : Fin N → Bits n) (u : Bits n) : ℝ :=
  ∑ i, chi u (a i)

lemma cayley_chi {n N : ℕ} (a : Fin N → Bits n) (u x : Bits n) :
    cayley a (chi u) x = (biasSum a u / N) * chi u x := by
  unfold cayley biasSum
  simp_rw [chi_add]
  rw [← Finset.mul_sum]
  ring

lemma fourier_translate {n : ℕ} (f : Bits n → ℝ) (u z : Bits n) :
    fourier (fun x => f (x+z)) u = chi u z * fourier f u := by
  have h := (translate z).sum_comp (fun x => chi u (x+z)*f x)
  change (∑ x, chi u ((x+z)+z)*f (x+z)) = ∑ x, chi u (x+z)*f x at h
  simp only [add_assoc, bits_add_self, add_zero, chi_add] at h
  rw [fourier, h, fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

lemma fourier_cayley {n N : ℕ} (a : Fin N → Bits n) (f : Bits n → ℝ) (u : Bits n) :
    fourier (cayley a f) u = (biasSum a u / N) * fourier f u := by
  change (∑ x, chi u x * ((∑ i, f (x+a i)) / (N:ℝ))) = _
  calc
    _ = (∑ i, fourier (fun x => f (x+a i)) u) / (N:ℝ) := by
      unfold fourier
      simp only [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [fourier_translate]
      rw [← Finset.sum_mul]
      unfold biasSum
      ring

lemma spectral_of_bias {n N : ℕ} (a : Fin N → Bits n) (hN : 0<N)
    (B : ℝ) (_hB : 0 ≤ B)
    (h : ∀ u : Bits n, u ≠ 0 → (biasSum a u)^2 ≤ B * N^2)
    (f : Bits n → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, (cayley a f x)^2 ≤ B * ∑ x, (f x)^2 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hc : (0:ℝ) < Fintype.card (Bits n) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← parseval, ← mul_assoc, mul_comm _ B, mul_assoc, ← parseval]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  rw [fourier_cayley, mul_pow]
  by_cases hz : u=0
  · subst u
    have hf0 : fourier f 0 = 0 := by simpa [fourier] using hf
    simp [hf0]
  · have hb : (biasSum a u / (N:ℝ))^2 ≤ B := by
      rw [div_pow]
      exact (div_le_iff₀ (sq_pos_of_ne_zero hn)).2 (by simpa using h u hz)
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
end SmallBias
