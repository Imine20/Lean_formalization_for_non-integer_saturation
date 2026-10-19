import FractionalDimension.WideSelectedWords
namespace FractionalDimension.WideCompleteOuter
open scoped BigOperators
open WideReplacement WideCompression WideWordOccurrences
noncomputable section

/-- The exact frozen block expression has only the advertised polynomial loss. -/
theorem block_polynomial (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) (s : ℕ) (hs : 3 ≤ s) :
    l^s + (s : ℝ)*l^(s-1) + (s : ℝ)^2*l^(s-3) ≤
      (1+(s : ℝ)+(s : ℝ)^2)*l^(s-3) := by
  have h0 : l^s ≤ l^(s-3) := pow_le_pow_of_le_one hl hl1 (by omega)
  have h1 : l^(s-1) ≤ l^(s-3) := pow_le_pow_of_le_one hl hl1 (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ s by positivity)
  nlinarith

variable {D J K : Type*} [Fintype D] [Group D] [Fintype J] [Nonempty J]
  [Fintype K] [Nonempty K] {s : ℕ} [NeZero s]

/-- Complete translation outer graph: zero outer error, actual average-fiber bias. -/
theorem complete_selected_bound (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (CongruenceExpanders.normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (F : D → EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    (hF : ∀ x, ‖F x‖ ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (hbias : ‖((baseProjection (X := D) (K := K)).comp (baseFiber F hF)).comp
      (baseProjection (X := D) (K := K))‖ ≤ b)
    (hparam : b ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    ‖selectedAverage (rotation (D := D)) t F 0 N‖ ≤
      ((1+(s : ℝ)+(s : ℝ)^2)*l^(s-3))^(N/s) := by
  have hh := selected_repeated_blocks (rotation (D := D)) t l h hl F hF 0 b
    (le_refl 0) hb (le_of_eq adjacency_error_zero) hbias (by simpa using hparam) hs N
  have hl0 := h.1
  exact hh.trans (pow_le_pow_left₀ (by positivity) (block_polynomial l h.1 hl s hs) _)
/-- The exact complete-outer doubled degree is a power of two whenever both
fixed occurrence degrees are powers of two. No intersection of degree sets. -/
theorem complete_degree_power_two (u v N : ℕ)
    (hD : Fintype.card D = 2^u) (hJ : Fintype.card J = 2^v) :
    Fintype.card (Occurrences (X := D) (D := D) (J := J) (s := s) N ⊕
      Occurrences (X := D) (D := D) (J := J) (s := s) N) =
      2^(1+u*(s+1)+v*N) := by
  rw [doubled_card, hD, hJ]
  simp only [← pow_mul, ← pow_add]
  conv_lhs => lhs; rw [show (2 : ℕ) = 2^1 by decide]
  rw [← pow_add]
  congr 1
  ring

end
end FractionalDimension.WideCompleteOuter
