import FractionalDimension.WideOccurrencePowers
namespace FractionalDimension.WideWordOccurrences
open scoped BigOperators
open WideReplacement WideMeanZero CongruenceExpanders
noncomputable section
variable {G I D J : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
  [Group D] [Fintype D] [Fintype J] [Nonempty J] {s : ℕ} [NeZero s]
local instance : DecidableEq D := Classical.decEq D

/-- The entire finite amplification from a genuine initial gap and actual
auxiliary spectral data. The label bijection e is fixed independently of G. -/
theorem prepowered_inverse_spectral (a0 : I → G) (nu : ℝ)
    (hgap : GKDistance.SpectralBound (normalizedAdj a0) nu) (q : ℕ)
    (e : D ≃ Labels I q) (t : J → Fin s → D) (l : ℝ)
    (haux : GKDistance.SpectralBound (normalizedAdj (fun j => (t j)⁻¹)) l)
    (hl : l ≤ 1) (hparam : nu^q ≤ l^2) (hs : 3 ≤ s) (N : ℕ) :
    GKDistance.SpectralBound
      (normalizedAdj (symmetrize (wordLabels WideCompleteOuter.rotation t
        (fun d => powerLabels a0 q (e d)) 0 N)))
      (((1+(s : ℝ)+(s : ℝ)^2)*l^(s-3))^(N/s)) := by
  apply complete_inverse_word_spectral t l haux hl _ (nu^q) _ hparam hs N
  rw [normalized_reindex e]
  exact powerLabels_spectral a0 nu hgap q

/-- Exact degree, including both endpoints, prepower labels, and inverse doubling. -/
theorem prepowered_degree (q : ℕ) (e : D ≃ Labels I q) (N : ℕ) :
    Fintype.card (Occurrences (X := D) (D := D) (J := J) (s := s) N ⊕
      Occurrences (X := D) (D := D) (J := J) (s := s) N) =
      2 * (Fintype.card I ^ (q*(s+1)) * Fintype.card J ^ N) := by
  have hc : Fintype.card D = Fintype.card I ^ q :=
    (Fintype.card_congr e).trans (labels_card q)
  rw [doubled_card, hc]
  simp only [← pow_mul, ← pow_add]
  congr 2
  congr 1
  ring

/-- A quotient-independent recipe in the original generator occurrence alphabet. -/
def prepoweredSource (q : ℕ) (e : D ≃ Labels I q) (t : J → Fin s → D) (N : ℕ) :=
  sourceWord WideCompleteOuter.rotation t (fun d => powerWords I q (e d)) 0 N

theorem prepoweredSource_length (q : ℕ) (e : D ≃ Labels I q) (t : J → Fin s → D)
    (N : ℕ) (p : Occurrences (X := D) (D := D) (J := J) (s := s) N) :
    (prepoweredSource q e t N p).length = (N+1)*q :=
  sourceWord_length _ _ _ q (fun _ => powerWords_length _ _) 0 N p

theorem prepoweredSource_eval (a0 : I → G) (q : ℕ) (e : D ≃ Labels I q)
    (t : J → Fin s → D) (N : ℕ)
    (p : Occurrences (X := D) (D := D) (J := J) (s := s) N) :
    wordEval a0 (prepoweredSource q e t N p) =
      wordLabels WideCompleteOuter.rotation t (fun d => powerLabels a0 q (e d)) 0 N p :=
  sourceWord_eval _ _ _ _ _ _ _
end
end FractionalDimension.WideWordOccurrences
