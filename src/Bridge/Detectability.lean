import Bridge.Pauli

namespace CSSHilbert
noncomputable local instance detectDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {n : ℕ} (CX CZ : Submodule (ZMod 2) (Bits n))

/-- Unnormalized genuine zero-coset vector, constructed by quotient extension. -/
noncomputable def vacuum (h : CX ≤ perp CZ) : cosetCode CX CZ :=
  extend CX CZ h (fun q => if q=0 then 1 else 0)

theorem vacuum_apply (h : CX ≤ perp CZ) (x : Bits n) :
    (vacuum CX CZ h).val x = if x ∈ CX then 1 else 0 := by
  classical
  change (if hx : x ∈ perp CZ then
    (if (Submodule.Quotient.mk ⟨x,hx⟩ : Cosets CX CZ) = 0 then 1 else 0) else 0) = _
  by_cases hx : x ∈ perp CZ
  · simp only [dif_pos hx, Submodule.Quotient.mk_eq_zero]
    rfl
  · have hc : x ∉ CX := fun hc => hx (h hc)
    simp [hx, hc]

/-- A centralizing Pauli can be scalar only if both binary components are stabilizers. -/
theorem scalar_centralizer_iff (h : CX ≤ perp CZ) (a b : Bits n)
    (ha : a ∈ perp CZ) (hb : b ∈ perp CX) :
    (∃ c : ℂ, compression CX CZ a b = c • LinearMap.id) ↔ a ∈ CX ∧ b ∈ CZ := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    have action (f : cosetCode CX CZ) (x : Bits n) :
        sign (dot b (x+a))*f.val (x+a) = c*f.val x := by
      have he := congrArg (fun g : cosetCode CX CZ => g.val x) (LinearMap.congr_fun hc f)
      change (compression CX CZ a b f).val x = c*f.val x at he
      rw [compression_centralizer CX CZ a b ha hb] at he
      exact he
    have hac : a ∈ CX := by
      by_contra hn
      have he := action (vacuum CX CZ h) a
      rw [bits_add_self, vacuum_apply, vacuum_apply] at he
      simp [dot, hn] at he
    have hc1 : c=1 := by
      have he := action (vacuum CX CZ h) 0
      simp [vacuum_apply, hac, dot_comm b a, hb a hac] at he
      exact he.symm
    have hbz : b ∈ perp (perp CZ) := by
      intro x hx
      have he := action (extend CX CZ h (fun _ => 1)) x
      have hxa : x+a ∈ perp CZ := (perp CZ).add_mem hx ha
      change sign (dot b (x+a)) * (if ht : x+a ∈ perp CZ then (1:ℂ) else 0) =
        c * (if ht : x ∈ perp CZ then 1 else 0) at he
      simp only [dif_pos hx, dif_pos hxa, mul_one, hc1] at he
      rw [dot_add_right, dot_comm b a, hb a hac, add_zero] at he
      exact (dot_comm x b).trans ((sign_eq_one _).mp he)
    exact ⟨hac, by simpa [perp_perp] using hbz⟩
  · rintro ⟨hac,hbz⟩
    exact ⟨1, by simp [compression_stabilizer CX CZ a b hac hbz]⟩

/-- The scalar-compression test is proved for the actual orthogonal compression. -/
theorem scalar_compression_iff (h : CX ≤ perp CZ) (a b : Bits n) :
    (∃ c : ℂ, compression CX CZ a b = c • LinearMap.id) ↔
      ¬((a ∈ perp CZ ∧ b ∈ perp CX) ∧ ¬(a ∈ CX ∧ b ∈ CZ)) := by
  by_cases hc : a ∈ perp CZ ∧ b ∈ perp CX
  · rw [scalar_centralizer_iff CX CZ h a b hc.1 hc.2]
    tauto
  · constructor
    · intro _ hh; exact hc hh.1
    · intro _; exact ⟨0, by simp [compression_zero CX CZ a b hc]⟩
end CSSHilbert
