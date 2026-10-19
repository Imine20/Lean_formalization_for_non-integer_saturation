import TowerSchreierLazyCompleted
import FractionalDimension.CayleyNormalization
import FractionalDimension.CanonicalCongruenceQuotient

noncomputable section
open scoped BigOperators

namespace FractionalDimension.CayleySideTransport
open GKDistance CongruenceExpanders

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

/-- Inversion permutes group elements; it does not change occurrence labels. -/
def invert (f : G → ℝ) (g : G) : ℝ := f g⁻¹

omit [Fintype G] in
@[simp] theorem invert_invert (f : G → ℝ) : invert (invert f) = f := by
  funext g
  simp [invert]

theorem sum_invert (f : G → ℝ) : ∑ g, invert f g = ∑ g, f g :=
  Equiv.sum_comp (Equiv.inv G) f

theorem energy_invert (f : G → ℝ) : energy (invert f) = energy f :=
  Equiv.sum_comp (Equiv.inv G) (fun g => (f g)^2)

theorem normSq_invert (f : G → ℝ) :
    Schreier.normSq (invert f) = Schreier.normSq f := by
  unfold Schreier.normSq
  rw [show (∑ g, (invert f g)^2) = ∑ g, (f g)^2 from energy_invert f]

omit [Fintype G] in
/-- Exact left/right conjugacy, reindexing all inverse occurrences bijectively.
No injectivity of the label map, positive degree or nontrivial-group premise. -/
theorem inversion_conjugacy (a : I → G) (invI : I ≃ I)
    (ha : ∀ i, a (invI i) = (a i)⁻¹) (f : G → ℝ) :
    normalizedAdj a f = invert (SchreierLazy.adjacency a (invert f)) := by
  funext g
  have hs : (∑ i, f (a i * g)) = ∑ i, f ((a i)⁻¹ * g) := by
    calc
      _ = ∑ i, f (a (invI i) * g) := (Equiv.sum_comp invI (fun i => f (a i * g))).symm
      _ = _ := by simp_rw [ha]
  simp only [normalizedAdj, leftAdj, invert, SchreierLazy.adjacency,
    mul_inv_rev, inv_inv]
  rw [hs]
  exact (div_eq_inv_mul _ _).symm

/-- The same real L2 contraction holds for the actual left averaging operator. -/
theorem left_sqrt_contraction (a : I → G) (invI : I ≃ I)
    (ha : ∀ i, a (invI i) = (a i)⁻¹) (nu : ℝ)
    (h : TowerSchreierLazyCompleted.RealMeanZeroContraction a nu)
    (f : G → ℝ) (hf : (∑ g, f g) = 0) :
    Real.sqrt (Schreier.normSq (normalizedAdj a f)) ≤
      nu * Real.sqrt (Schreier.normSq f) := by
  have hi : (∑ g, invert f g) = 0 := (sum_invert f).trans hf
  have hc := h (invert f) hi
  rw [inversion_conjugacy a invI ha, normSq_invert, ← normSq_invert f]
  exact hc

/-- Convert the normalized square-root convention to GK's unnormalized energy.
Nonnegativity of nu is explicit, including for a trivial mean-zero space. -/
theorem spectralBound_of_right_contraction (a : I → G) (invI : I ≃ I)
    (ha : ∀ i, a (invI i) = (a i)⁻¹) (nu : ℝ) (hnu : 0 ≤ nu)
    (h : TowerSchreierLazyCompleted.RealMeanZeroContraction a nu) :
    SpectralBound (normalizedAdj a) nu := by
  refine ⟨hnu, ?_⟩
  intro f hf
  have hc := left_sqrt_contraction a invI ha nu h f hf
  have hn (v : G → ℝ) : 0 ≤ Schreier.normSq v := by
    exact div_nonneg (Finset.sum_nonneg fun g _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hc
  rw [← pow_two, ← pow_two, Real.sq_sqrt (hn _), mul_pow,
    Real.sq_sqrt (hn _)] at hsq
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  change energy (normalizedAdj a f) / (Fintype.card G : ℝ) ≤
    nu^2 * (energy f / (Fintype.card G : ℝ)) at hsq
  rw [← mul_div_assoc] at hsq
  exact (div_le_div_iff_of_pos_right hcard).mp hsq

/-- Fixed integral lazy Schreier labels have the genuine left-convention bound,
conditional only on the original ambient uniform Poincare input. -/
theorem fixed_lazy_tower_left {J : Type*} [Fintype J] [Nonempty J]
    (a : J → TowerSchreier.ZSL) (invJ : J → J)
    (hi : Function.Involutive invJ) (ha : ∀ j, a (invJ j) = (a j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare
      (fun j => FractionalDimension.CongruenceTower.integerReduction u (a j)) g) :
    0 < Real.sqrt (1 - min g 1 / 2) ∧ Real.sqrt (1 - min g 1 / 2) < 1 ∧
    ∀ u, SpectralBound
      (normalizedAdj (fun p => FractionalDimension.CongruenceTower.fromGammaThree u
        (TowerSchreierLazyCompleted.labels a p))) (Real.sqrt (1 - min g 1 / 2)) := by
  have ht := TowerSchreierLazyCompleted.fixed_lazy_tower a invJ hi ha g hg ambient
  refine ⟨ht.2.2.2.1, ht.2.2.2.2.1, ?_⟩
  intro u
  apply spectralBound_of_right_contraction _
    (ht.1.toPerm (TowerSchreierLazyCompleted.inverse a invJ)) _
    _ (Real.sqrt_nonneg _) (ht.2.2.2.2.2 u)
  intro p
  change FractionalDimension.CongruenceTower.fromGammaThree u
    (TowerSchreierLazyCompleted.labels a (TowerSchreierLazyCompleted.inverse a invJ p)) = _
  rw [ht.2.1 p, map_inv]


/-- Honest reindexing through a group isomorphism transports the actual left
averaging operator and its real mean-zero bound, with every occurrence retained. -/
theorem spectralBound_transport {H : Type*} [Group H] [Fintype H]
    (e : G ≃* H) (a : I → G) (nu : ℝ)
    (h : SpectralBound (normalizedAdj (fun i => e (a i))) nu) :
    SpectralBound (normalizedAdj a) nu := by
  refine ⟨h.1, ?_⟩
  intro f hf
  let fH : H → ℝ := fun x => f (e.symm x)
  have hsum : (∑ x, fH x) = ∑ x, f x := Equiv.sum_comp e.symm.toEquiv f
  have henergy : energy fH = energy f :=
    Equiv.sum_comp e.symm.toEquiv (fun x => (f x)^2)
  have hadj (x : G) : normalizedAdj (fun i => e (a i)) fH (e x) =
      normalizedAdj a f x := by
    simp only [normalizedAdj, leftAdj, fH, ← map_mul, MulEquiv.symm_apply_apply]
  have henergyAdj : energy (normalizedAdj (fun i => e (a i)) fH) =
      energy (normalizedAdj a f) := by
    calc
      _ = ∑ x : G, (normalizedAdj (fun i => e (a i)) fH (e x))^2 :=
        (Equiv.sum_comp e.toEquiv
          (fun y => (normalizedAdj (fun i => e (a i)) fH y)^2)).symm
      _ = _ := by simp_rw [hadj]; rfl
  have hc := h.2 fH (hsum.trans hf)
  rw [henergyAdj, henergy] at hc
  exact hc

/-- Finiteness is constructed from the proved canonical group isomorphism. -/
def quotientFintype (u : ℕ) :
    Fintype (CanonicalCongruenceQuotient.GammaQuotient u) :=
  Fintype.ofEquiv (CongruenceTower.Level u)
    (CanonicalCongruenceQuotient.canonicalEquiv u).symm.toEquiv

/-- The original integer-congruence quotient receives precisely the same fixed
integral labels; neither a substitute word-group law nor a gap is postulated. -/
theorem fixed_lazy_quotient_left {J : Type*} [Fintype J] [Nonempty J]
    (a : J → TowerSchreier.ZSL) (invJ : J → J)
    (hi : Function.Involutive invJ) (ha : ∀ j, a (invJ j) = (a j)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare (fun j => CongruenceTower.integerReduction u (a j)) g) :
    0 < Real.sqrt (1 - min g 1 / 2) ∧ Real.sqrt (1 - min g 1 / 2) < 1 ∧
    ∀ u, letI : Fintype (CanonicalCongruenceQuotient.GammaQuotient u) := quotientFintype u
      SpectralBound (normalizedAdj (fun p =>
        (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a p) :
          CanonicalCongruenceQuotient.GammaQuotient u)))
        (Real.sqrt (1 - min g 1 / 2)) := by
  have ht := fixed_lazy_tower_left a invJ hi ha g hg ambient
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro u
  letI : Fintype (CanonicalCongruenceQuotient.GammaQuotient u) := quotientFintype u
  apply spectralBound_transport (CanonicalCongruenceQuotient.canonicalEquiv u)
    (fun p => (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a p) :
      CanonicalCongruenceQuotient.GammaQuotient u))
  simpa only [CanonicalCongruenceQuotient.canonicalEquiv_mk] using ht.2.2 u

omit [Fintype G] [Fintype I] in
/-- Coherent quotient reduction of the same fixed integer occurrence recipe. -/
theorem quotient_labels_coherent {J : Type*} (a : J → TowerSchreier.ZSL)
    {u v : ℕ} (hvu : v ≤ u) (p : Sum (TowerSchreier.Base × J) (TowerSchreier.Base × J)) :
    CanonicalCongruenceQuotient.quotientReduce hvu
      (QuotientGroup.mk (TowerSchreierLazyCompleted.labels a p)) =
      QuotientGroup.mk (TowerSchreierLazyCompleted.labels a p) :=
  CanonicalCongruenceQuotient.quotientReduce_mk hvu _
end FractionalDimension.CayleySideTransport