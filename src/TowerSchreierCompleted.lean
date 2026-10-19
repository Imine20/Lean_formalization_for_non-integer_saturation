import TowerSchreier
import FractionalDimension.SL2Mod3Transversal
noncomputable section
open FractionalDimension.CongruenceTower
namespace TowerSchreierCompleted
open TowerSchreier
abbrev transversal : Base → ZSL := FractionalDimension.SL2Mod3Transversal.transversal
 theorem transversal_spec (k : Base) : integerReduction 0 (transversal k) = k :=
  FractionalDimension.SL2Mod3Transversal.transversal_reduces k
 theorem card_base : Fintype.card Base = 24 :=
  FractionalDimension.SL2Mod3Transversal.card_Mod3SL2
variable {I : Type*}
def labels (a : I → ZSL) : Base × I → GammaThree :=
  integralLabel transversal transversal_spec a
 theorem degree [Fintype I] : Fintype.card (Base × I) = 24 * Fintype.card I := by
  rw [Fintype.card_prod, card_base]
 theorem coherent (a : I → ZSL) {u v : ℕ} (h : v ≤ u) (p : Base × I) :
    reduce h (fromGammaThree u (labels a p)) = fromGammaThree v (labels a p) :=
  fromGammaThree_compat h _
 theorem uniform_transfer [Fintype I] (a : I → ZSL) (inv : I → I)
    (hi : Function.Involutive inv) (ha : ∀ i, a (inv i) = (a i)⁻¹)
    (g : ℝ) (ambient : ∀ u, Schreier.Poincare (fun i => integerReduction u (a i)) g) :
    ∃ r : (Base × I) ≃ (Base × I), Function.Involutive r ∧
      (∀ p, labels a (r p) = (labels a p)⁻¹) ∧
      Fintype.card (Base × I) = 24 * Fintype.card I ∧
      ∀ u, Schreier.Poincare (fun p => fromGammaThree u (labels a p)) g := by
  exact ⟨Schreier.inverseEquiv (integerReduction 0) a inv hi ha,
    Schreier.reverse_involutive _ _ _ hi ha,
    integral_inverse transversal transversal_spec a inv ha, degree,
    fun u => transfer transversal transversal_spec a u g (ambient u)⟩
end TowerSchreierCompleted
