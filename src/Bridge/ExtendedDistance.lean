import Bridge.Distance
namespace CSSHilbert
open FractionalDimension
variable {n xChecks zChecks : ℕ}
variable (HX : Matrix (Fin xChecks) (Fin n) F2)
  (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)

/-- Actual quantum Pauli distance, with infinity when every Pauli is detectable. -/
noncomputable def quantumDistance : WithTop ℕ := sInf {w | ∃ p : Pauli n,
  (¬∃ c : ℂ, compression (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) p.1 p.2 =
    c • LinearMap.id) ∧ (pauliWeight p : WithTop ℕ) = w}
noncomputable def binaryDistance : WithTop ℕ := sInf {w | ∃ p : Pauli n,
  (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ∧ (pauliWeight p : WithTop ℕ) = w}

theorem quantumDistance_eq_binaryDistance : quantumDistance HX HZ = binaryDistance HX HZ orth := by
  unfold quantumDistance binaryDistance
  congr 1
  ext w
  simp only [Set.mem_setOf_eq, matrix_logical_iff_nonscalar HX HZ orth]

theorem quantumDistance_eq_top_iff : quantumDistance HX HZ = ⊤ ↔
    ¬(CSSMatrices.toBinaryStabilizer HX HZ orth).HasLogical := by
  rw [quantumDistance_eq_binaryDistance HX HZ orth]
  constructor
  · intro ht hlog
    obtain ⟨p,hp⟩ := hlog
    have he : binaryDistance HX HZ orth ≤ (pauliWeight p : WithTop ℕ) := sInf_le ⟨p,hp,rfl⟩
    rw [ht] at he
    exact (WithTop.coe_lt_top (pauliWeight p)).not_ge he
  · intro hn
    have he : {w : WithTop ℕ | ∃ p : Pauli n,
        (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ∧ (pauliWeight p : WithTop ℕ) = w} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p,hp,_⟩
      exact hn ⟨p,hp⟩
    unfold binaryDistance
    rw [he, sInf_empty]

theorem distanceAtLeast_iff_le_quantumDistance (d : ℕ) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).DistanceAtLeast d ↔
      (d : WithTop ℕ) ≤ quantumDistance HX HZ := by
  rw [quantumDistance_eq_binaryDistance HX HZ orth]
  constructor
  · intro hd
    apply le_sInf
    rintro w ⟨p,hp,rfl⟩
    exact WithTop.coe_le_coe.mpr (hd p hp)
  · intro hd p hp
    have he : binaryDistance HX HZ orth ≤ (pauliWeight p : WithTop ℕ) := sInf_le ⟨p,hp,rfl⟩
    exact WithTop.coe_le_coe.mp (hd.trans he)
/-- The extended distance is the attained minimum whenever a binary logical exists. -/
theorem quantumDistance_attained_extended
    (hlog : (CSSMatrices.toBinaryStabilizer HX HZ orth).HasLogical) :
    ∃ p : Pauli n, (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical p ∧
      quantumDistance HX HZ = (pauliWeight p : WithTop ℕ) ∧
      ∀ q : Pauli n, (CSSMatrices.toBinaryStabilizer HX HZ orth).Logical q →
        pauliWeight p ≤ pauliWeight q := by
  obtain ⟨p,hp,_,hmin⟩ := quantumDistance_attained HX HZ orth hlog
  refine ⟨p,hp,?_,hmin⟩
  apply le_antisymm
  · exact sInf_le ⟨p,(matrix_logical_iff_nonscalar HX HZ orth p).mp hp,rfl⟩
  · exact (distanceAtLeast_iff_le_quantumDistance HX HZ orth (pauliWeight p)).mp hmin
end CSSHilbert
