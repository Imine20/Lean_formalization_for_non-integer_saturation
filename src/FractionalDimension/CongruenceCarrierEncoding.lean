import FractionalDimension.CongruenceDigits
import FractionalDimension.CarrierGeometry
import Mathlib.Data.Fin.Tuple.Basic

/-! The concrete nonabelian congruence group, with its genuine coherent carrier labels. -/
namespace FractionalDimension.CongruenceDigits

/-- Reindex recursive prefix words by the carrier's actual ordered digit positions. -/
noncomputable def tupleEquiv (b : ℕ) : (m : ℕ) → Words b m ≃ (Fin m → Fin b)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := by intro w; cases w; rfl
      right_inv := by intro f; funext i; exact Fin.elim0 i }
  | m+1 =>
    (Equiv.prodCongr (tupleEquiv b m) (Equiv.refl (Fin b))).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (m+1) => Fin b)))

@[simp] theorem tupleEquiv_succ_castSucc (b m : ℕ) (w : Words b (m+1)) (i : Fin m) :
    tupleEquiv b (m+1) w i.castSucc = tupleEquiv b m w.1 i := by
  change Fin.snoc (α := fun _ : Fin (m+1) => Fin b)
    (tupleEquiv b m w.1) w.2 i.castSucc = tupleEquiv b m w.1 i
  simp only [Fin.snoc_castSucc]

/-- This set equivalence changes only labels, preserving the original group type. -/
noncomputable def carrierEncoding (ell m : ℕ) :
    CongruenceTower.H ell m ≃ CarrierGeometry.DigitWord (branching ell) m :=
  (wordEquiv ell m).trans (tupleEquiv (branching ell) m)

@[simp] theorem carrierEncoding_succ_prefix (ell m : ℕ)
    (A : CongruenceTower.H ell (m+1)) (i : Fin m) :
    carrierEncoding ell (m+1) A i.castSucc =
      carrierEncoding ell m (CongruenceTower.prefixReduction (Nat.le_succ m) A) i := by
  simp only [carrierEncoding,Equiv.trans_apply,tupleEquiv_succ_castSucc,wordEquiv_succ_prefix]

/-- Every coarse prefix is exactly the original congruence reduction. -/
theorem carrierEncoding_prefix (ell m k : ℕ) (hkm : k≤m)
    (A : CongruenceTower.H ell m) (i : Fin k) :
    carrierEncoding ell m A (Fin.castLE hkm i) =
      carrierEncoding ell k (CongruenceTower.prefixReduction hkm A) i := by
  induction m with
  | zero =>
    have hk : k=0 := by omega
    subst k
    exact Fin.elim0 i
  | succ m ih =>
    by_cases hlast : k=m+1
    · subst k
      have hp : CongruenceTower.prefixReduction hkm A=A := by
        exact CongruenceTower.reduce_refl _ _
      simp only [hp]
      rfl
    · have hk : k≤m := by omega
      have hcast : Fin.castLE hkm i = (Fin.castLE hk i).castSucc := by ext; rfl
      rw [hcast,carrierEncoding_succ_prefix]
      rw [ih hk]
      rw [CongruenceTower.prefixReduction_comp]

end FractionalDimension.CongruenceDigits