import FractionalDimension.ParameterRecipes

set_option maxHeartbeats 3000000
namespace FractionalDimension.ParameterConclusion
open scoped BigOperators
open GKDistance CongruenceExpanders WideWordOccurrences ParameterAuxiliary
noncomputable section
universe u

/-- Conditional only on the genuine original uniform gap. All finite integer
recipes and degrees are chosen before the group-family layer. -/
theorem almost_ramanujan_words (I : Type*) [Fintype I] [Nonempty I]
    (epsilon nu : ℝ) (he : 0 < epsilon) (hn : 0 ≤ nu) (hn1 : nu < 1) :
    ∃ h pad : ℕ, Fintype.card I+pad = 2^h ∧
    ∃ s q v : ℕ, ∃ hs : 4 ≤ s,
      letI : NeZero s := ⟨by omega⟩
      0 < q ∧ 0 < v ∧
      ∃ e : BitGroup (h*q) ≃ Labels (I ⊕ Fin pad) q,
      ∃ t : Fin (2^v) → Fin s → BitGroup (h*q),
      (∀ j, (t j)⁻¹ = t j) ∧
      ∀ L : ℝ, ∃ k : ℕ,
        let N := s*k
        let Delta : ℕ := 2^(1+h*q*(s+1)+v*N)
        let P := Occurrences (X := BitGroup (h*q)) (D := BitGroup (h*q))
          (J := Fin (2^v)) (s := s) N
        let w : P ⊕ P → List (I ⊕ I) := ParameterRecipes.source e t N
        L ≤ (Delta:ℝ) ∧ Fintype.card (P ⊕ P) = Delta ∧
        (∀ p, w (Sum.swap p) = (w p).reverse.map Sum.swap) ∧
        ∀ (G : Type u) [Group G] [Fintype G] (a : I → G),
          SpectralBound (normalizedAdj a) nu →
          Nonempty (InverseLabels (fun p => wordEval (symmetrize a) (w p))) ∧
          SpectralBound (normalizedAdj (fun p => wordEval (symmetrize a) (w p)))
            (2*(Delta:ℝ)^(-1/2+epsilon)) := by
  obtain ⟨h,pad,hcard,s,q,v,hs,hq,hv,e,t,hinv,hall⟩ :=
    ParameterAmplification.uniform I epsilon nu he hn hn1
  letI : NeZero s := ⟨by omega⟩
  refine ⟨h,pad,hcard,s,q,v,hs,hq,hv,e,t,hinv,?_⟩
  intro L
  obtain ⟨k,hlarge,hbound⟩ := hall L
  have hdelta : 2 * ((2^(h*q))^(s+1) * (2^v)^(s*k)) =
      2^(1+h*q*(s+1)+v*(s*k)) := by
    simp only [pow_add, pow_mul, pow_one]
    ring
  refine ⟨k,?_,ParameterRecipes.degree (s*k),?_,?_⟩
  · simpa only [hdelta] using hlarge
  · exact ParameterRecipes.source_inverse e t (s*k)
  · intro G _ _ a hgap
    have heval := funext (ParameterRecipes.source_eval a e t (s*k))
    rw [heval]
    refine ⟨⟨symmetrizeInverse _⟩, ?_⟩
    simpa only [hdelta] using hbound G a hgap

end
end FractionalDimension.ParameterConclusion
