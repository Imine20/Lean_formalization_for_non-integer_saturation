import Schreier
import FractionalDimension.CongruenceTower

noncomputable section
open FractionalDimension.CongruenceTower
namespace TowerSchreier
abbrev ZSL := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev Base := SL 0
abbrev modThree (u : ℕ) : SL u →* Base := slReduction (Nat.zero_le u)

variable (t : Base → ZSL) (ht : ∀ k, integerReduction 0 (t k) = k)

def sectionAt (u : ℕ) (k : Base) : SL u := integerReduction u (t k)

theorem sectionAt_spec (ht : ∀ k, integerReduction 0 (t k) = k) (u : ℕ) (k : Base) :
    modThree u (sectionAt t u k) = k := by
  rw [sectionAt, modThree, integerReduction_compat, ht]

variable {I : Type*} (a : I → ZSL)

/-- A single finite integral occurrence family, independent of depth. -/
def integralLabel (p : Base × I) : GammaThree :=
  Schreier.label (integerReduction 0) t ht a p

theorem label_reduction (u : ℕ) (p : Base × I) :
    fromGammaThree u (integralLabel t ht a p) =
      Schreier.label (modThree u) (sectionAt t u) (sectionAt_spec t ht u)
        (fun i => integerReduction u (a i)) p := by
  apply Subtype.ext
  change integerReduction u (t p.1 * a p.2 *
    (t (p.1 * integerReduction 0 (a p.2)))⁻¹) = _
  simp [Schreier.label, sectionAt, modThree, integerReduction_compat]

theorem labels_coherent {u v : ℕ} (hvu : v ≤ u) (p : Base × I) :
    reduce hvu (fromGammaThree u (integralLabel t ht a p)) =
      fromGammaThree v (integralLabel t ht a p) :=
  fromGammaThree_compat hvu _

theorem integral_inverse (inv : I → I) (ha : ∀ i, a (inv i) = (a i)⁻¹)
    (p : Base × I) :
    integralLabel t ht a (Schreier.reverse (integerReduction 0) a inv p) =
      (integralLabel t ht a p)⁻¹ :=
  Schreier.label_reverse _ _ _ _ _ ha p

theorem transfer [Fintype I] (u : ℕ) (gap : ℝ)
    (ambient : Schreier.Poincare (fun i => integerReduction u (a i)) gap) :
    Schreier.Poincare (fun p => fromGammaThree u (integralLabel t ht a p)) gap := by
  have h := Schreier.transfer (modThree u) (sectionAt t u) (sectionAt_spec t ht u)
    (fun i => integerReduction u (a i)) gap ambient
  have hF : Schreier.kernelFintype (modThree u) = levelFintype u :=
    Subsingleton.elim _ _
  change @Schreier.Poincare (Level u) (Base × I) (Level u).toGroup
    (Schreier.kernelFintype (modThree u)) _
    (Schreier.label (modThree u) (sectionAt t u) (sectionAt_spec t ht u)
      (fun i => integerReduction u (a i))) gap at h
  rw [hF] at h
  simpa only [label_reduction t ht a] using h
end TowerSchreier
