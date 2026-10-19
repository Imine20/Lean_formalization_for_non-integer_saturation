import FractionalDimension.ConductorConjugation

namespace FractionalDimension.ConductorCharacters
open ConductorRestriction
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem representation_nonzero (n : ℕ) (ρ : Representation ℂ (G n) V)
    (g : G n) {v : V} (hv : v ≠ 0) : ρ g v ≠ 0 := by
  intro h
  apply hv
  have hh := congrArg (ρ g⁻¹) h
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply, map_zero] using hh

/-- Transport is derived from the actual kernel-coordinate conjugation and trace identity. -/
theorem transport_weight (l k : ℕ) (hkl : k ≤ l)
    (ρ : Representation ℂ (G (l+k)) V) (g : G (l+k)) (A : C k) (v : V)
    (hv : ∀ X, kernelRepresentation l k hkl ρ (Multiplicative.ofAdd X) v =
      character k A X • v) :
    ∀ X, kernelRepresentation l k hkl ρ (Multiplicative.ofAdd X) (ρ g v) =
      character k (conjugate k (reduction (by omega : k ≤ l+k) g) A) X • ρ g v := by
  intro X
  let r := reduction (by omega : k ≤ l+k)
  let Z := conjugate k (r g⁻¹) X
  let enc := fun T : C k => (HalfLevelCoordinates.kernelEquiv l k hkl (Multiplicative.ofAdd T)).val
  have hc : enc Z = g⁻¹ * enc X * g := by
    simpa only [inv_inv] using kernel_conjugate l k hkl g⁻¹ X
  have he : enc X * g = g * enc Z := by rw [hc]; simp [mul_assoc]
  change ρ (enc X) (ρ g v) = _
  calc
    ρ (enc X) (ρ g v) = ρ (enc X * g) v := by rw [map_mul]; rfl
    _ = ρ (g * enc Z) v := by rw [he]
    _ = ρ g (ρ (enc Z) v) := by rw [map_mul]; rfl
    _ = ρ g (character k A Z • v) := by rw [show ρ (enc Z) v = character k A Z • v from hv Z]
    _ = character k A Z • ρ g v := map_smul _ _ _
    _ = character k (conjugate k (r g) A) X • ρ g v := by
      congr 1
      simp only [character_apply, Z, map_inv]
      rw [← pairing_conjugate]

end FractionalDimension.ConductorCharacters
