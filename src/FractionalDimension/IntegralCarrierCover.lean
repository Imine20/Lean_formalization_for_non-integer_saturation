import FractionalDimension.OriginalCarrierCover
import FractionalDimension.CanonicalCongruenceQuotient

/-!
# The exact integer-congruence-quotient carrier

Cells are labeled by Gamma(3)/Gamma(3^(ell*m+1)) itself. Canonical reduction,
proved by integral elementary-matrix lifts, supplies coherent prefix labels.
All carrier covering conclusions use the exact original nonabelian group.
-/

namespace FractionalDimension.CarrierGeometry

noncomputable instance gammaQuotientFintype (u : ℕ) :
    Fintype (CanonicalCongruenceQuotient.GammaQuotient u) :=
  Fintype.ofEquiv (CongruenceTower.Level u)
    (CanonicalCongruenceQuotient.canonicalEquiv u).symm.toEquiv

/-- Coherent digit labels on the manuscript's exact original quotient group. -/
noncomputable def integralPrefixEncoding (ell m : ℕ) :
    CanonicalCongruenceQuotient.GammaQuotient (ell*m) ≃
      DigitWord (CongruenceDigits.branching ell) m :=
  (CanonicalCongruenceQuotient.canonicalEquiv (ell*m)).toEquiv.trans
    (CongruenceDigits.carrierEncoding ell m)

/-- Prefix truncation is the actual quotient reduction of the same integer
representative, not a newly assigned digitwise group operation. -/
theorem integralPrefixEncoding_prefix (ell m k : ℕ) (hkm : k ≤ m)
    (A : CanonicalCongruenceQuotient.GammaQuotient (ell*m)) (i : Fin k) :
    integralPrefixEncoding ell m A (Fin.castLE hkm i) =
      integralPrefixEncoding ell k
        (CanonicalCongruenceQuotient.quotientReduce (Nat.mul_le_mul_left ell hkm) A) i := by
  have hcanon : CanonicalCongruenceQuotient.canonicalEquiv (ell*k)
      (CanonicalCongruenceQuotient.quotientReduce (Nat.mul_le_mul_left ell hkm) A) =
      CongruenceTower.prefixReduction hkm
        (CanonicalCongruenceQuotient.canonicalEquiv (ell*m) A) := by
    change CanonicalCongruenceQuotient.canonicalEquiv (ell*k)
      ((CanonicalCongruenceQuotient.canonicalEquiv (ell*k)).symm
        (CongruenceTower.reduce (Nat.mul_le_mul_left ell hkm)
          (CanonicalCongruenceQuotient.canonicalEquiv (ell*m) A))) = _
    exact MulEquiv.apply_symm_apply _ _
  have hp := CongruenceDigits.carrierEncoding_prefix ell m k hkm
    (CanonicalCongruenceQuotient.canonicalEquiv (ell*m) A) i
  change CongruenceDigits.carrierEncoding ell m
    (CanonicalCongruenceQuotient.canonicalEquiv (ell*m) A) (Fin.castLE hkm i) =
    CongruenceDigits.carrierEncoding ell k
      (CanonicalCongruenceQuotient.canonicalEquiv (ell*k)
        (CanonicalCongruenceQuotient.quotientReduce (Nat.mul_le_mul_left ell hkm) A)) i
  rw [hcanon]
  exact hp

noncomputable def integralCarrierEncoding (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    CanonicalCongruenceQuotient.GammaQuotient (ell*m) ≃
      DigitWord (CongruenceDigits.branching ell) (balancedRatios lo hi theta m).length :=
  (integralPrefixEncoding ell m).trans
    (Equiv.arrowCongr (finCongr (by simp [balancedRatios])) (Equiv.refl _))

noncomputable def integralCarrierSize (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) : ℕ :=
  Fintype.card (Cell (CanonicalCongruenceQuotient.GammaQuotient (ell*m))
    (balancedRatios lo hi theta m).prod)

noncomputable def integralCarrierGraph (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    SimpleGraph (Fin (integralCarrierSize ell lo hi theta m)) :=
  (cellGraph (balancedRatios lo hi theta m) (integralCarrierEncoding ell lo hi theta m)).overFin rfl

/-- Exact cell count for the original integer quotient carrier. -/
theorem integralCarrierSize_eq (ell lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    integralCarrierSize ell lo hi theta m =
      (CongruenceDigits.branching ell)^m*(BalancedScales.scale lo hi theta m)^2 := by
  unfold integralCarrierSize
  rw [cell_card, sheet_card_from_encoding _ (integralCarrierEncoding ell lo hi theta m),
    balancedRatios_prod]
  simp [balancedRatios]

/-- Every scale of the exact original quotient carrier has the proved uniform
cover, without external geometric hypotheses. -/
theorem integral_carrier_uniformCover {ell lo hi : ℕ} {theta alpha : ℝ}
    (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha =
      (CongruenceDigits.branching ell:ℝ)) :
    UniformCover (integralCarrierSize ell lo hi theta)
      (integralCarrierGraph ell lo hi theta) (alpha+2) := by
  have hb : 1 ≤ CongruenceDigits.branching ell := one_le_pow₀ (by decide : 1 ≤ (3:ℕ))
  exact balanced_carrier_uniformCover
    (H := fun m => CanonicalCongruenceQuotient.GammaQuotient (ell*m))
    hlo horder hlodd hhodd ht0 ht1 ha hb hgrowth (integralCarrierEncoding ell lo hi theta)

/-- For every beta>2, an actual adjacent-odd balanced recipe on the exact
Gamma(3)/Gamma(3^(ell*m+1)) sheets has UniformCover exponent beta. -/
theorem integral_carrier_cover_exists {beta : ℝ} (hb : 2 < beta) :
    ∃ ell lo hi : ℕ, ∃ theta : ℝ,
      0 < ell ∧ 3 ≤ lo ∧ hi = lo+2 ∧ Odd lo ∧ Odd hi ∧
      0 ≤ theta ∧ theta ≤ 1 ∧
      UniformCover (integralCarrierSize ell lo hi theta)
        (integralCarrierGraph ell lo hi theta) beta := by
  obtain ⟨ell,lo,hi,theta,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hgrowth⟩ :=
    BalancedScales.actual_balanced_parameters hb
  have horder : lo ≤ hi := by omega
  have hcover := integral_carrier_uniformCover hlo horder hlodd hhodd ht0 ht1
    (show 0 ≤ beta-2 by linarith) hgrowth
  have heq : beta-2+2 = beta := by ring
  rw [heq] at hcover
  exact ⟨ell,lo,hi,theta,hell,hlo,hhi,hlodd,hhodd,ht0,ht1,hcover⟩

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.integralPrefixEncoding_prefix
#print axioms FractionalDimension.CarrierGeometry.integralCarrierSize_eq
#print axioms FractionalDimension.CarrierGeometry.integral_carrier_uniformCover
#print axioms FractionalDimension.CarrierGeometry.integral_carrier_cover_exists