import Bridge.Dimension

namespace CSSHilbert
noncomputable def P {n} (a b : Bits n) : Hilbert n →ₗ[ℂ] Hilbert n := (X a).comp (Z b)
@[simp] theorem P_apply {n} (a b x : Bits n) (f : Hilbert n) :
    P a b f x = sign (dot b (x+a))*f (x+a) := rfl

theorem P_mul {n} (a b c d : Bits n) :
    (P a b).comp (P c d) = sign (dot b c) • P (a+c) (b+d) := by
  ext f x
  simp only [LinearMap.comp_apply, P_apply, LinearMap.smul_apply,
    PiLp.smul_apply, smul_eq_mul, dot_add_left, dot_add_right, sign_add]
  have h : x + (a+c) = x+a+c := (add_assoc _ _ _).symm
  rw [h]
  ring_nf
  simp only [pow_two, sign_sq, mul_one]

/-- Every canonical stabilizer product acts literally as identity. -/
theorem stabilizer_identity {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (ha : a ∈ CX) (hb : b ∈ CZ) (f : cosetCode CX CZ) :
    P a b f.val = f.val := by
  have hz : Z b f.val = f.val := (z_fixed_iff CZ f.val).mpr f.property.1 b hb
  change X a (Z b f.val) = f.val
  rw [hz]
  ext x
  exact f.property.2 a ha x

/-- Centralizer elements preserve the genuine common eigenspace. -/
theorem centralizer_preserves {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (ha : a ∈ perp CZ) (hb : b ∈ perp CX)
    (f : cosetCode CX CZ) : P a b f.val ∈ cosetCode CX CZ := by
  constructor
  · intro x hx
    have hxa : x+a ∉ perp CZ := by
      intro hh
      exact hx (by simpa using (perp CZ).sub_mem hh ha)
    simp [P_apply, f.property.1 (x+a) hxa]
  · intro c hc x
    simp only [P_apply]
    have he : x+c+a = (x+a)+c := by abel
    rw [he, f.property.2 c hc, dot_add_right, dot_comm b c, hb c hc,
      add_zero]

noncomputable def compression {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) : cosetCode CX CZ →ₗ[ℂ] cosetCode CX CZ :=
  (cosetCode CX CZ).orthogonalProjection.toLinearMap.comp
    ((P a b).comp (cosetCode CX CZ).subtype)

theorem compression_stabilizer {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (ha : a ∈ CX) (hb : b ∈ CZ) :
    compression CX CZ a b = LinearMap.id := by
  apply LinearMap.ext
  intro f
  change (cosetCode CX CZ).orthogonalProjection (P a b f.val) = f
  rw [stabilizer_identity CX CZ a b ha hb,
    Submodule.orthogonalProjection_mem_subspace_eq_self]

theorem compression_centralizer {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (ha : a ∈ perp CZ) (hb : b ∈ perp CX) (f : cosetCode CX CZ) :
    (compression CX CZ a b f).val = P a b f.val := by
  exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self
    (⟨P a b f.val, centralizer_preserves CX CZ a b ha hb f⟩ : cosetCode CX CZ))

/-- A commuting involution flips the inner product if it anticommutes with an error. -/
theorem inner_zero_of_anticommutes {n} (U T : Hilbert n →ₗ[ℂ] Hilbert n)
    (hU : ∀ f g, inner ℂ (U f) (U g) = inner ℂ f g)
    (hT : U.comp T = -(T.comp U)) (f g : Hilbert n)
    (hf : U f = f) (hg : U g = g) : inner ℂ g (T f) = 0 := by
  have he := hU g (T f)
  have ht := LinearMap.congr_fun hT f
  change U (T f) = -(T (U f)) at ht
  rw [hf] at ht
  rw [hg, ht, inner_neg_right] at he
  have hz : (2 : ℂ)*inner ℂ g (T f) = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
theorem X_P_anticommutes {n} (a b c : Bits n) (h : dot b c ≠ 0) :
    (X c).comp (P a b) = -((P a b).comp (X c)) := by
  ext f x
  change sign (dot b (x+c+a)) * f (x+c+a) =
    -(sign (dot b (x+a)) * f (x+a+c))
  rw [show x+c+a = (x+a)+c by abel, dot_add_right, sign_add]
  rw [show sign (dot b c) = -1 from if_neg h]
  ring

theorem Z_P_anticommutes {n} (a b d : Bits n) (h : dot d a ≠ 0) :
    (Z d).comp (P a b) = -((P a b).comp (Z d)) := by
  ext f x
  change sign (dot d x) * (sign (dot b (x+a)) * f (x+a)) =
    -(sign (dot b (x+a)) * (sign (dot d (x+a)) * f (x+a)))
  simp only [dot_add_right, sign_add]
  rw [show sign (dot d a) = -1 from if_neg h]
  ring

/-- An actual anticommuting original-space check forces zero compression. -/
theorem compression_zero {n} (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) (h : ¬(a ∈ perp CZ ∧ b ∈ perp CX)) :
    compression CX CZ a b = 0 := by
  classical
  apply LinearMap.ext
  intro f
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change inner ℂ (compression CX CZ a b f)
    ((cosetCode CX CZ).orthogonalProjection (P a b f.val)) = 0
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left]
  by_cases ha : a ∈ perp CZ
  · have hb : b ∉ perp CX := fun hb => h ⟨ha,hb⟩
    obtain ⟨c, hc, hbc⟩ : ∃ c ∈ CX, dot b c ≠ 0 := by
      simpa [perp, dot_comm] using hb
    apply inner_zero_of_anticommutes (X c) (P a b) (X_inner c) (X_P_anticommutes a b c hbc)
    · ext x; exact f.property.2 c hc x
    · ext x; exact (compression CX CZ a b f).property.2 c hc x
  · obtain ⟨d, hd, hda⟩ : ∃ d ∈ CZ, dot d a ≠ 0 := by simpa [perp] using ha
    apply inner_zero_of_anticommutes (Z d) (P a b) (Z_inner d) (Z_P_anticommutes a b d hda)
    · exact (z_fixed_iff CZ f.val).mpr f.property.1 d hd
    · exact (z_fixed_iff CZ _).mpr (compression CX CZ a b f).property.1 d hd
end CSSHilbert
