import FractionalDimension.WideMeanZeroBias
namespace FractionalDimension.WideMeanZero
open scoped BigOperators
open WideReplacement WideCompression WideWordOccurrences CongruenceExpanders
noncomputable section
variable {G D J : Type*} [Group G] [Fintype G] [Group D] [Fintype D]
  [Fintype J] [Nonempty J] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- Complete-outer finite amplification on the SAME finite group. The initial
spectral input is a genuine normalized Cayley gap, not a compression certificate.
Auxiliary data and all finite labels are fixed before the transition count N. -/
theorem complete_word_spectral (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (a : D → G) (b : ℝ)
    (hgap : GKDistance.SpectralBound (normalizedAdj a) b)
    (hparam : b ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    GKDistance.SpectralBound
      (normalizedAdj (wordLabels WideCompleteOuter.rotation t a 0 N))
      (((1+(s : ℝ)+(s : ℝ)^2)*l^(s-3))^(N/s)) := by
  have hl0 := h.1
  apply word_spectral_of_norm _ _ _ _ _ _ (by positivity)
  by_cases hc : Nonempty (Coordinates G)
  · letI := hc
    exact WideCompleteOuter.complete_selected_bound t l h hl (fiber a) (fiber_norm a)
      b hgap.1 (WideBias.projected_fiber_norm _ _ b hgap.1 (meanFiber_norm a b hgap))
      hparam hs N
  · haveI : IsEmpty (Coordinates G) := not_nonempty_iff.mp hc
    have hz : selectedAverage WideCompleteOuter.rotation t (fiber a) 0 N = 0 :=
      Subsingleton.elim _ _
    rw [hz, norm_zero]
    positivity

/-- Inverse occurrence labels double the exact degree and preserve this bound. -/
theorem complete_inverse_word_spectral (t : J → Fin s → D) (l : ℝ)
    (h : GKDistance.SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (a : D → G) (b : ℝ)
    (hgap : GKDistance.SpectralBound (normalizedAdj a) b)
    (hparam : b ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    GKDistance.SpectralBound
      (normalizedAdj (symmetrize (wordLabels WideCompleteOuter.rotation t a 0 N)))
      (((1+(s : ℝ)+(s : ℝ)^2)*l^(s-3))^(N/s)) :=
  normalized_symmetrize _ _ (complete_word_spectral t l h hl a b hgap hparam hs N)
end
end FractionalDimension.WideMeanZero
