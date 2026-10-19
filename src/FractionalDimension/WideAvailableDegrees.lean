import FractionalDimension.WideDegreeDecay
namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement CongruenceExpanders
noncomputable section
variable {G I D J : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
  [Group D] [Fintype D] [Fintype J] [Nonempty J] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Conditional available degrees on the same group, from actual initial and
auxiliary data. The strict NUMERICAL condition is still to be furnished by
auxiliary existence/parameter selection; it is not assumed as a spectral conclusion. -/
theorem arbitrarily_large_available (a0 : I → G) (nu : ℝ)
    (hgap : GKDistance.SpectralBound (normalizedAdj a0) nu) (q : ℕ)
    (e : D ≃ Labels I q) (t : J → Fin s → D) (l : ℝ)
    (haux : GKDistance.SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (hparam : nu^q ≤ l^2) (hs : 3 ≤ s)
    (hd : 1 < (Fintype.card J : ℝ)) (beta : ℝ)
    (hstrict : ((1+(s : ℝ)+(s : ℝ)^2)*l^(s-3)) *
      ((Fintype.card J : ℝ)^s)^beta < 1) (L : ℝ) :
    ∃ k : ℕ,
      let N := s*k
      let Delta := 2 * (Fintype.card D ^ (s+1) * Fintype.card J ^ N)
      L ≤ (Delta : ℝ) ∧
      GKDistance.SpectralBound
        (normalizedAdj (symmetrize (wordLabels WideCompleteOuter.rotation t
          (fun d => powerLabels a0 q (e d)) 0 N)))
        (2*(Delta : ℝ)^(-beta)) := by
  let A : ℝ := 2*(Fintype.card D : ℝ)^(s+1)
  let d : ℝ := (Fintype.card J : ℝ)^s
  let B : ℝ := (1+(s : ℝ)+(s : ℝ)^2)*l^(s-3)
  have hA : 0 < A := by dsimp [A]; positivity
  have hd' : 1 < d := one_lt_pow₀ hd (NeZero.ne s)
  have hl0 := haux.1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨k,hlarge,hdec⟩ := WideDegreeDecay.exists_large_degree A d B beta L hA hd' hB hstrict
  refine ⟨k, ?_⟩
  dsimp only
  have he : ((2 * (Fintype.card D^(s+1) * Fintype.card J^(s*k)) : ℕ) : ℝ) = A*d^k := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, A, d, ← pow_mul]
    ring
  rw [he]
  refine ⟨hlarge, ?_⟩
  have hh := prepowered_inverse_spectral a0 nu hgap q e t l haux hl hparam hs (s*k)
  have hf : s*k/s = k := by rw [Nat.mul_comm, Nat.mul_div_left k (NeZero.pos s)]
  rw [hf] at hh
  exact spectral_mono hh hdec
end
end FractionalDimension.WideWordOccurrences
