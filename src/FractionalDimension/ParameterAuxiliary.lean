import FractionalDimension.CayleyNormalization
import SmallBias.Degree

set_option maxHeartbeats 2000000
namespace FractionalDimension.ParameterAuxiliary
open scoped BigOperators
open GKDistance CongruenceExpanders

/-- The cloud uses the actual elementary abelian group, in multiplicative notation. -/
abbrev BitGroup (n : ℕ) := Multiplicative (SmallBias.Bits n)

/-- No support quotient: every auxiliary occurrence survives. -/
theorem exists_cloud (s q N : ℕ) (hN : 0 < N) :
    ∃ t : Fin N → Fin s → BitGroup q,
      (∀ j, (t j)⁻¹ = t j) ∧
      SpectralBound (normalizedAdj (fun j => (t j)⁻¹))
        (Real.sqrt (8 * (s*q+1) / (N : ℝ))) := by
  obtain ⟨a, hinv, ha⟩ := SmallBias.exists_cloud_auxiliary s q N hN
  let t : Fin N → Fin s → BitGroup q := fun j i => Multiplicative.ofAdd (a j i)
  have hi : ∀ j, (t j)⁻¹ = t j := by
    intro j
    funext i
    change -(a j i) = a j i
    exact neg_eq_iff_add_eq_zero.mpr (SmallBias.bits_add_self (a j i))
  refine ⟨t, hi, Real.sqrt_nonneg _, ?_⟩
  intro f hf
  let f' : (Fin s → SmallBias.Bits q) → ℝ := fun x => f (fun i => Multiplicative.ofAdd (x i))
  let e : (Fin s → SmallBias.Bits q) ≃ (Fin s → BitGroup q) :=
    Equiv.piCongrRight (fun _ => Multiplicative.ofAdd)
  have hs (g : (Fin s → BitGroup q) → ℝ) : (∑ x, g (e x)) = ∑ x, g x := e.sum_comp g
  have hf' : ∑ x, f' x = 0 := (hs f).trans hf
  have hb := ha f' hf'
  have he : ∀ x, normalizedAdj (fun j => (t j)⁻¹) f (e x) =
      SmallBias.cloudCayley a f' x := by
    intro x
    simp only [hi, normalizedAdj, leftAdj, Fintype.card_fin,
      SmallBias.cloudCayley, div_eq_mul_inv]
    rw [mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext i
    change a j i + x i = x i + a j i
    exact add_comm _ _
  change (∑ x, (normalizedAdj (fun j => (t j)⁻¹) f x)^2) ≤ _
  rw [← hs (fun x => (normalizedAdj (fun j => (t j)⁻¹) f x)^2)]
  simp_rw [he]
  rw [Real.sq_sqrt (by positivity)]
  unfold energy
  rw [← hs (fun x => (f x)^2)]
  exact hb

 theorem card_bitGroup (n : ℕ) : Fintype.card (BitGroup n) = 2^n :=
  (Fintype.card_congr Multiplicative.ofAdd).symm.trans (SmallBias.card_bits n)

 theorem exists_dyadic_cloud (s q v : ℕ) :
    ∃ t : Fin (2^v) → Fin s → BitGroup q,
      (∀ j, (t j)⁻¹ = t j) ∧
      SpectralBound (normalizedAdj (fun j => (t j)⁻¹))
        (Real.sqrt (8 * (s*q+1) / (2^v : ℕ))) :=
  exists_cloud s q (2^v) (by positivity)

/-- The inverse occurrence is literally the same index, even for zero or
repeated translations. -/
def inverseOccurrences {s q N : ℕ} (t : Fin N → Fin s → BitGroup q)
    (ht : ∀ j, (t j)⁻¹ = t j) : InverseLabels t where
  pairing := Equiv.refl _
  involutive := fun _ => rfl
  inverse := fun j => (ht j).symm

@[simp] theorem inverseOccurrences_apply {s q N : ℕ}
    (t : Fin N → Fin s → BitGroup q) (ht : ∀ j, (t j)⁻¹ = t j) (j : Fin N) :
    (inverseOccurrences t ht).pairing j = id j := rfl

end FractionalDimension.ParameterAuxiliary
