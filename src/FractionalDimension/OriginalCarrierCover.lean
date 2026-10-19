import FractionalDimension.BalancedCarrierCover
import FractionalDimension.BalancedParameters
import FractionalDimension.CongruenceCarrierEncoding

/-!
# Concrete nonabelian congruence-carrier uniform covering

The sheet type is the genuine principal congruence kernel in finite SL2, and
its digit labeling is the proved coherent congruence-prefix encoding. No
componentwise group law is introduced. The separately proved canonical integer-quotient identification can be
used to transport this same graph without changing the group law.
-/

namespace FractionalDimension.CarrierGeometry

/-- Only the digit index type is cast to the actual ratio-list length. -/
noncomputable def originalCarrierEncoding (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    CongruenceTower.H ell m ≃
      DigitWord (CongruenceDigits.branching ell) (balancedRatios lo hi theta m).length :=
  (CongruenceDigits.carrierEncoding ell m).trans
    (Equiv.arrowCongr (finCongr (by simp [balancedRatios])) (Equiv.refl _))

noncomputable def originalCarrierSize (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) : ℕ :=
  Fintype.card (Cell (CongruenceTower.H ell m) (balancedRatios lo hi theta m).prod)

/-- Finite indexing of the actual licensed-wall quotient cell graph, retaining
the genuine nonabelian sheet group. -/
noncomputable def originalCarrierGraph (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    SimpleGraph (Fin (originalCarrierSize ell lo hi theta m)) :=
  (cellGraph (balancedRatios lo hi theta m) (originalCarrierEncoding ell lo hi theta m)).overFin rfl

/-- Full all-scale covering for the concrete congruence-group carrier. -/
theorem original_carrier_uniformCover {ell lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha =
      (CongruenceDigits.branching ell:ℝ)) :
    UniformCover (originalCarrierSize ell lo hi theta)
      (originalCarrierGraph ell lo hi theta) (alpha+2) := by
  have hb : 1 ≤ CongruenceDigits.branching ell := by
    exact one_le_pow₀ (by decide : 1 ≤ (3:ℕ))
  have hcover := balanced_carrier_uniformCover
    (H := fun m => CongruenceTower.H ell m) hlo horder hlodd hhodd ht0 ht1 ha hb hgrowth
    (originalCarrierEncoding ell lo hi theta)
  exact hcover

/-- For every beta>2 the manuscript's adjacent-odd floor-increment recipe
produces a concrete nonabelian carrier with uniform cover exponent beta.
No cover, ball-growth, separator, or balance hypothesis is assumed. -/
theorem original_carrier_cover_exists {beta : ℝ} (hb : 2 < beta) :
    ∃ ell lo hi : ℕ, ∃ theta : ℝ,
      0 < ell ∧ 3 ≤ lo ∧ hi = lo+2 ∧ Odd lo ∧ Odd hi ∧
      0 ≤ theta ∧ theta ≤ 1 ∧
      UniformCover (originalCarrierSize ell lo hi theta)
        (originalCarrierGraph ell lo hi theta) beta := by
  obtain ⟨ell,lo,hi,theta,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hgrowth⟩ :=
    BalancedScales.actual_balanced_parameters hb
  have horder : lo ≤ hi := by omega
  have hcover := original_carrier_uniformCover hlo horder hlodd hhodd ht0 ht1
    (show 0 ≤ beta-2 by linarith) hgrowth
  have heq : beta-2+2 = beta := by ring
  rw [heq] at hcover
  exact ⟨ell,lo,hi,theta,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hcover⟩

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.original_carrier_uniformCover
#print axioms FractionalDimension.CarrierGeometry.original_carrier_cover_exists