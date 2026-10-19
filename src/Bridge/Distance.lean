import Bridge.BinaryModel
namespace CSSHilbert
open FractionalDimension
variable {n xChecks zChecks : ℕ}
variable (HX : Matrix (Fin xChecks) (Fin n) F2)
  (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)

/-- When the logical sector is nonempty the quantum distance is an attained minimum. -/
theorem quantumDistance_attained
    (hlog : (CSSMatrices.toBinaryStabilizer HX HZ orth).HasLogical) :
    ∃ p : Pauli n, (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ∧
      pauliWeight p = quantumPauliDistance HX HZ ∧
      ∀ q : Pauli n, (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical q →
        pauliWeight p ≤ pauliWeight q := by
  let S : Set ℕ := {w | ∃ p : Pauli n,
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ∧ pauliWeight p = w}
  have hs : S.Nonempty := by obtain ⟨p,hp⟩ := hlog; exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,he⟩ := Nat.sInf_mem hs
  refine ⟨p,hp,?_,?_⟩
  · rw [quantumPauliDistance_eq HX HZ orth]
    exact he
  · intro q hq
    rw [he]
    exact Nat.sInf_le ⟨q,hq,rfl⟩

/-- Every sub-distance Pauli is quantum detectable exactly when the binary distance bound holds. -/
theorem distanceAtLeast_iff_quantum_detectable (d : ℕ) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).DistanceAtLeast d ↔
      ∀ p : Pauli n, pauliWeight p < d →
        ∃ c : ℂ, compression (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) p.1 p.2 =
          c • LinearMap.id := by
  constructor
  · intro hd p hp
    by_contra hn
    have hl := (matrix_logical_iff_nonscalar HX HZ orth p).mpr hn
    exact (Nat.not_le_of_lt hp) (hd p hl)
  · intro hd p hp
    by_contra hn
    have hs := hd p (Nat.lt_of_not_ge hn)
    exact ((matrix_logical_iff_nonscalar HX HZ orth p).mp hp) hs
end CSSHilbert
