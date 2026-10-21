import FractionalDimension.CayleySideTransport
import FractionalDimension.ParameterConclusion

noncomputable section
open scoped BigOperators

namespace FractionalDimension.UniformCongruenceWords
open GKDistance CongruenceExpanders CayleySideTransport

/-- The one depth-independent lazy integer Schreier occurrence alphabet. -/
abbrev LazyIndex (J : Type*) := Sum (TowerSchreier.Base × J) (TowerSchreier.Base × J)

/-- Word evaluation commutes with the actual group homomorphism. -/
theorem wordEval_map {G H I : Type*} [Group G] [Group H]
    (phi : G →* H) (a : I → G) (w : List I) :
    phi (wordEval a w) = wordEval (fun i => phi (a i)) w := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [wordEval_cons, map_mul, ih]

theorem symmetrize_map {G H I : Type*} [Group G] [Group H]
    (phi : G →* H) (a : I → G) :
    (fun i => phi (symmetrize a i)) = symmetrize (fun i => phi (a i)) := by
  funext i
  cases i <;> simp [symmetrize]

theorem quotient_wordEval {J : Type*} (u : ℕ)
    (a : J → CongruenceTower.GammaThree) (w : List (J ⊕ J)) :
    (QuotientGroup.mk (wordEval (symmetrize a) w) :
      CanonicalCongruenceQuotient.GammaQuotient u) =
    wordEval (symmetrize (fun j => (QuotientGroup.mk (a j) :
      CanonicalCongruenceQuotient.GammaQuotient u))) w := by
  have h := wordEval_map (QuotientGroup.mk' (CanonicalCongruenceQuotient.GammaInside u))
    (symmetrize a) w
  rw [symmetrize_map] at h
  exact h

/-- Reindex every occurrence bijectively; do not deduplicate generator images. -/
theorem normalizedAdj_reindex {G I P : Type*} [Group G]
    [Fintype G] [Fintype I] [Fintype P] (e : I ≃ P) (a : P → G) :
    normalizedAdj (fun i => a (e i)) = normalizedAdj a := by
  funext f g
  simp only [normalizedAdj, leftAdj, Fintype.card_congr e]
  rw [Equiv.sum_comp e (fun p => f (a p * g))]

/-- A dyadic degree at least1024 is exactly a positive1024-multiple. -/
theorem dyadic_multiple {E : ℕ} (hlarge : 1024 ≤ 2^E) :
    10 ≤ E ∧ ∃ d : ℕ, 0 < d ∧ 2^E = 1024*d := by
  have hE : 10 ≤ E := by
    by_contra hn
    have he : E ≤ 9 := by omega
    have hp : 2^E ≤ 2^9 := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) he
    norm_num at hp
    omega
  refine ⟨hE, 2^(E-10), by positivity, ?_⟩
  calc
    2^E = 2^(10+(E-10)) := by congr 1; omega
    _ = 2^10*2^(E-10) := pow_add _ _ _
    _ = 1024*2^(E-10) := by norm_num

/-- An OUTPUT containing the actual fixed integral word recipe and its proved
all-depth spectral bounds. None of these fields is an input to the existence proof. -/
structure Family {J : Type*} (a : J → TowerSchreier.ZSL) (epsilon L : ℝ) where
  exponent : ℕ
  d : ℕ
  exponent_min : 10 ≤ exponent
  positive : 0 < d
  degree_eq : 2^exponent = 1024*d
  large : L ≤ (1024*d : ℕ)
  words : Fin (1024*d) → List (LazyIndex J ⊕ LazyIndex J)
  inverse : Fin (1024*d) ≃ Fin (1024*d)
  inverse_involutive : Function.Involutive inverse
  word_inverse : ∀ i, words (inverse i) = (words i).reverse.map Sum.swap
  labels : Fin (1024*d) → CongruenceTower.GammaThree
  labels_eval : ∀ i, labels i =
    wordEval (symmetrize (TowerSchreierLazyCompleted.labels a)) (words i)
  inverse_labels : ∀ i, labels (inverse i) = (labels i)⁻¹
  coherent : ∀ {u v : ℕ} (hvu : v ≤ u) i,
    CanonicalCongruenceQuotient.quotientReduce hvu (QuotientGroup.mk (labels i)) =
      QuotientGroup.mk (labels i)
  spectral : ∀ u,
    letI : Fintype (CanonicalCongruenceQuotient.GammaQuotient u) := quotientFintype u
    SpectralBound (normalizedAdj (fun i => (QuotientGroup.mk (labels i) :
      CanonicalCongruenceQuotient.GammaQuotient u)))
      (2*(1024*d : ℕ)^(-1/2+epsilon))

/-- One actual integral word list, inverse recipe and degree are selected before
ALL original congruence-quotient depths. Only the genuine uniform ambient gap remains. -/
theorem exists_uniform_family {J : Type*} [Fintype J] [Nonempty J]
    (a : J → TowerSchreier.ZSL) (invJ : J → J)
    (hi : Function.Involutive invJ) (ha : ∀ j, a (invJ j) = (a j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare (fun j => CongruenceTower.integerReduction u (a j)) g)
    (epsilon : ℝ) (he : 0 < epsilon) (L : ℝ) : Nonempty (Family a epsilon L) := by
  classical
  let K := LazyIndex J
  let nu := Real.sqrt (1-min g 1/2)
  have hbase := fixed_lazy_quotient_left a invJ hi ha g hg ambient
  obtain ⟨h,pad,hpad,s,q,v,hs,rest⟩ :=
    ParameterConclusion.almost_ramanujan_words K epsilon nu he (Real.sqrt_nonneg _) hbase.2.1
  letI : NeZero s := ⟨by omega⟩
  obtain ⟨hq,hv,e,t,ht,hall⟩ := rest
  obtain ⟨k,hlarge,hcard,hword,hspectral⟩ := hall (max L 1024)
  let E := 1+h*q*(s+1)+v*(s*k)
  let P := WideWordOccurrences.Occurrences (X := ParameterAuxiliary.BitGroup (h*q))
    (D := ParameterAuxiliary.BitGroup (h*q)) (J := Fin (2^v)) (s := s) (s*k)
  let w : P ⊕ P → List (K ⊕ K) := ParameterRecipes.source e t (s*k)
  have hnat : 1024 ≤ 2^E := by
    exact_mod_cast (le_max_right L 1024).trans hlarge
  obtain ⟨hE,d,hd,hDelta⟩ := dyadic_multiple hnat
  have hcard' : Fintype.card (P ⊕ P) = 1024*d := hcard.trans hDelta
  let r : Fin (1024*d) ≃ P ⊕ P := (Fintype.equivOfCardEq
    (by simpa only [Fintype.card_fin] using hcard')).symm
  let words : Fin (1024*d) → List (K ⊕ K) := fun i => w (r i)
  let inv : Fin (1024*d) ≃ Fin (1024*d) :=
    (r.trans (Equiv.sumComm P P)).trans r.symm
  have hinv : Function.Involutive inv := by
    intro i
    simp [inv, Equiv.trans_apply]
  have hwords : ∀ i, words (inv i) = (words i).reverse.map Sum.swap := by
    intro i
    simpa only [words, inv, Equiv.trans_apply, Equiv.apply_symm_apply, w, Equiv.sumComm_apply] using hword (r i)
  let b : Fin (1024*d) → CongruenceTower.GammaThree :=
    fun i => wordEval (symmetrize (TowerSchreierLazyCompleted.labels a)) (words i)
  have hb : ∀ i, b (inv i) = (b i)⁻¹ := by
    intro i
    dsimp only [b]
    rw [hwords]
    exact wordEval_inverse _ (symmetrizeInverse (TowerSchreierLazyCompleted.labels a)) _
  refine ⟨{
    exponent := E
    d := d
    exponent_min := hE
    positive := hd
    degree_eq := hDelta
    large := ?_
    words := words
    inverse := inv
    inverse_involutive := hinv
    word_inverse := hwords
    labels := b
    labels_eval := fun _ => rfl
    inverse_labels := hb
    coherent := fun hvu i => CanonicalCongruenceQuotient.quotientReduce_mk hvu (b i)
    spectral := ?_ }⟩
  · have hc : L ≤ (2^E : ℕ) := (le_max_left L 1024).trans hlarge
    simpa only [hDelta] using hc
  · intro u
    letI : Fintype (CanonicalCongruenceQuotient.GammaQuotient u) := quotientFintype u
    have hgap := hbase.2.2 u
    obtain ⟨_,hbound⟩ := hspectral (CanonicalCongruenceQuotient.GammaQuotient u)
      (fun i => (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a i) :
        CanonicalCongruenceQuotient.GammaQuotient u)) hgap
    have heval : (fun i => (QuotientGroup.mk (b i) :
        CanonicalCongruenceQuotient.GammaQuotient u)) =
        fun i => wordEval (symmetrize (fun j =>
          (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a j) :
            CanonicalCongruenceQuotient.GammaQuotient u))) (w (r i)) := by
      funext i
      exact quotient_wordEval u (TowerSchreierLazyCompleted.labels a) (words i)
    rw [heval, normalizedAdj_reindex r (fun p => wordEval
      (symmetrize (fun j => (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a j) :
        CanonicalCongruenceQuotient.GammaQuotient u))) (w p))]
    have hbound' : SpectralBound (normalizedAdj (fun p => wordEval
      (symmetrize (fun j => (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a j) :
        CanonicalCongruenceQuotient.GammaQuotient u))) (w p)))
      (2*((2^E : ℕ):ℝ)^(-1/2+epsilon)) := hbound
    simpa only [hDelta] using hbound'

end FractionalDimension.UniformCongruenceWords