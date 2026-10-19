import TowerSchreierCompleted
import SchreierLazy
noncomputable section
open scoped BigOperators
open FractionalDimension.CongruenceTower TowerSchreier SchreierLazy
namespace TowerSchreierLazyCompleted
variable {I : Type*} [Fintype I] [Nonempty I]
/-- A single integral occurrence family, chosen before the congruence level. -/
def labels (a : I → ZSL) : Sum (Base × I) (Base × I) → GammaThree :=
  lazyLabels (TowerSchreierCompleted.labels a)
def inverse (a : I → ZSL) (inv : I → I) :
    Sum (Base × I) (Base × I) → Sum (Base × I) (Base × I) :=
  Sum.map (Schreier.reverse (integerReduction 0) a inv) id
 omit [Fintype I] [Nonempty I] in
 theorem inverse_involutive (a : I → ZSL) (inv : I → I)
    (hi : Function.Involutive inv) (ha : ∀ i, a (inv i) = (a i)⁻¹) :
    Function.Involutive (inverse a inv) := by
  intro p
  cases p with
  | inl p => exact congrArg Sum.inl (Schreier.reverse_involutive _ _ _ hi ha p)
  | inr p => rfl
 omit [Fintype I] [Nonempty I] in
 theorem inverse_labels (a : I → ZSL) (inv : I → I)
    (ha : ∀ i, a (inv i) = (a i)⁻¹) (p : Sum (Base × I) (Base × I)) :
    labels a (inverse a inv p) = (labels a p)⁻¹ := by
  cases p with
  | inl p => exact integral_inverse _ TowerSchreierCompleted.transversal_spec _ inv ha p
  | inr p => simp [labels, inverse, lazyLabels]
 omit [Nonempty I] in
 theorem degree : Fintype.card (Sum (Base × I) (Base × I)) = 48 * Fintype.card I := by
  rw [Fintype.card_sum, TowerSchreierCompleted.degree]
  omega
 omit [Fintype I] [Nonempty I] in
 theorem coherent (a : I → ZSL) {u v : ℕ} (h : v ≤ u)
    (p : Sum (Base × I) (Base × I)) :
    reduce h (fromGammaThree u (labels a p)) = fromGammaThree v (labels a p) :=
  fromGammaThree_compat h _
 omit [Fintype I] [Nonempty I] in
 theorem reduction_labels (a : I → ZSL) (u : ℕ) :
    (fun p => fromGammaThree u (labels a p)) =
      lazyLabels (fun p => fromGammaThree u (TowerSchreierCompleted.labels a p)) := by
  funext p
  cases p <;> simp [labels, lazyLabels]
/-- The actual real mean-zero adjacency norm predicate, with normalized counting measure. -/
def RealMeanZeroContraction {X J : Type*} [Group X] [Fintype X] [Fintype J]
    (a : J → X) (nu : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 →
    Real.sqrt (Schreier.normSq (adjacency a f)) ≤ nu * Real.sqrt (Schreier.normSq f)
 theorem sqrt_contraction {X J : Type*} [Group X] [Fintype X] [Fintype J] [Nonempty J]
    (a : J → X) (g : ℝ) (hp : Schreier.Poincare a g) :
    RealMeanZeroContraction (lazyLabels a) (Real.sqrt (1 - min g 1 / 2)) := by
  intro f hf
  rw [lazy_adjacency]
  have h := lazy_poincare a g hp f hf
  calc
    _ ≤ Real.sqrt ((1 - min g 1 / 2) * Schreier.normSq f) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_mul (by have := min_le_right g (1 : ℝ); linarith) _
/-- Conditional bridge only: the genuine uniform ambient gap remains an input. -/
 theorem fixed_lazy_tower (a : I → ZSL) (inv : I → I)
    (hi : Function.Involutive inv) (ha : ∀ i, a (inv i) = (a i)⁻¹)
    (g : ℝ) (hg : 0 < g)
    (ambient : ∀ u, Schreier.Poincare (fun i => integerReduction u (a i)) g) :
    Function.Involutive (inverse a inv) ∧
    (∀ p, labels a (inverse a inv p) = (labels a p)⁻¹) ∧
    Fintype.card (Sum (Base × I) (Base × I)) = 48 * Fintype.card I ∧
    0 < Real.sqrt (1 - min g 1 / 2) ∧ Real.sqrt (1 - min g 1 / 2) < 1 ∧
    ∀ u, RealMeanZeroContraction (fun p => fromGammaThree u (labels a p))
      (Real.sqrt (1 - min g 1 / 2)) := by
  refine ⟨inverse_involutive a inv hi ha, inverse_labels a inv ha, degree,
    (rate g hg).1, (rate g hg).2, ?_⟩
  intro u
  rw [reduction_labels]
  exact sqrt_contraction _ g (transfer _ TowerSchreierCompleted.transversal_spec a u g (ambient u))
 theorem uniform_squared_contraction (a : I → ZSL) (g : ℝ)
    (ambient : ∀ u, Schreier.Poincare (fun i => integerReduction u (a i)) g) :
    ∀ u (f : Level u → ℝ), (∑ x, f x) = 0 →
      Schreier.normSq (adjacency (fun p => fromGammaThree u (labels a p)) f) ≤
        (1 - min g 1 / 2) * Schreier.normSq f := by
  intro u f hf
  rw [reduction_labels, lazy_adjacency]
  exact lazy_poincare _ g
    (transfer _ TowerSchreierCompleted.transversal_spec a u g (ambient u)) f hf
 theorem uniform_mean (a : I → ZSL) (u : ℕ) (f : Level u → ℝ) :
    ∑ x, adjacency (fun p => fromGammaThree u (labels a p)) f x = ∑ x, f x :=
  mean_preserved _ _
end TowerSchreierLazyCompleted
