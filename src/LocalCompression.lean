import LocalOperators
namespace CSSHilbert
noncomputable section
open scoped BigOperators
open FractionalDimension
variable {n : ℕ}

/-- The same physical orthogonal compression, linear in an arbitrary error operator. -/
def compressOperator (CX CZ : Submodule (ZMod 2) (Bits n)) :
    Module.End ℂ (Hilbert n) →ₗ[ℂ] Module.End ℂ (cosetCode CX CZ) where
  toFun T := (cosetCode CX CZ).orthogonalProjection.toLinearMap.comp
    (T.comp (cosetCode CX CZ).subtype)
  map_add' T U := by ext f; simp
  map_smul' c T := by ext f; simp

@[simp] theorem compressOperator_pauli (CX CZ : Submodule (ZMod 2) (Bits n))
    (a b : Bits n) : compressOperator CX CZ (P a b) = compression CX CZ a b := rfl

/-- Scalar operators form an actual submodule, so finite error expansions compress scalarly. -/
def scalarOperators (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (Module.End ℂ V) := LinearMap.range
      ({ toFun := fun c : ℂ => c • (LinearMap.id : Module.End ℂ V)
         map_add' := by intro c d; exact add_smul _ _ _
         map_smul' := by intro c d; exact mul_smul _ _ _ } : ℂ →ₗ[ℂ] Module.End ℂ V)

@[simp] theorem mem_scalarOperators {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) : T ∈ scalarOperators V ↔ ∃ c : ℂ, T = c • LinearMap.id := by
  change (∃ c : ℂ, c • LinearMap.id = T) ↔ _
  simp only [eq_comm]

/-- No hypothesis beyond physical locality is needed for the all-operator criterion. -/
theorem all_local_scalar_iff_pauli (CX CZ : Submodule (ZMod 2) (Bits n))
    (R : Finset (Fin n)) :
    (∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, compressOperator CX CZ T = c • LinearMap.id) ↔
    (∀ p : Pauli n, Supported p R →
      ∃ c : ℂ, compression CX CZ p.1 p.2 = c • LinearMap.id) := by
  classical
  constructor
  · intro h p hp
    exact h (P p.1 p.2) ((pauli_supported_iff _ _ _).mpr hp)
  · intro h T hT
    rw [← mem_scalarOperators]
    rw [local_pauli_expansion T R hT, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_sum]
    apply Submodule.sum_mem
    intro b _
    split_ifs with hp
    · rw [map_smul]
      apply Submodule.smul_mem
      exact (mem_scalarOperators _).mpr (h (a,b) hp)
    · simp only [map_zero]
      exact Submodule.zero_mem _

/-- Structural CSS centralizer calculation for any existing binary stabilizer. -/
theorem centralizer_of_css_stabilizer (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n))
    (hs : C.stabilizer = CX.prod CZ) (p : Pauli n) :
    p ∈ C.centralizer ↔ p.1 ∈ perp CZ ∧ p.2 ∈ perp CX := by
  constructor
  · intro h
    constructor
    · intro b hb
      have he := h (0,b) (by rw [hs]; exact ⟨CX.zero_mem,hb⟩)
      simpa [symplectic, dot, mul_comm] using he
    · intro a ha
      have he := h (a,0) (by rw [hs]; exact ⟨ha,CZ.zero_mem⟩)
      simpa [symplectic, dot, Finset.sum_neg_distrib, mul_comm] using he
  · rintro ⟨ha,hb⟩ q hq
    rw [hs] at hq
    rw [symplectic, Finset.sum_sub_distrib]
    change dot p.1 q.2 - dot p.2 q.1 = 0
    rw [dot_comm p.1 q.2, ha q.2 hq.2, dot_comm p.2 q.1, hb q.1 hq.1, sub_self]

/-- General row spaces: neither finite row indexing nor row independence is required. -/
theorem correctable_iff_all_local_scalar_general (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) :
    C.Correctable R ↔ ∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, compressOperator CX CZ T = c • LinearMap.id := by
  rw [all_local_scalar_iff_pauli, BinaryStabilizer.correctable_iff_no_logical]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  rw [scalar_compression_iff CX CZ h]
  have hc := centralizer_of_css_stabilizer C CX CZ hs p
  change (¬(p ∈ C.centralizer ∧ p ∉ C.stabilizer)) ↔ _
  rw [hc, hs]
  rfl

/-- The code for arbitrary original row families is exactly the producer's rowCode. -/
theorem correctable_arbitrary_rows {ι κ : Type*} (hx : ι → Bits n) (hz : κ → Bits n)
    (C : BinaryStabilizer n)
    (h : Submodule.span (ZMod 2) (Set.range hx) ≤ perp (Submodule.span (ZMod 2) (Set.range hz)))
    (hs : C.stabilizer = (Submodule.span (ZMod 2) (Set.range hx)).prod
      (Submodule.span (ZMod 2) (Set.range hz))) (R : Finset (Fin n)) :
    C.Correctable R ↔ ∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, (rowCode hx hz).orthogonalProjection.toLinearMap.comp
        (T.comp (rowCode hx hz).subtype) = c • LinearMap.id := by
  rw [rowCode_eq_cosetCode]
  exact correctable_iff_all_local_scalar_general C _ _ h hs R

variable {xChecks zChecks : ℕ}
variable (HX : Matrix (Fin xChecks) (Fin n) F2)
  (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)

/-- Binary correctability is exactly scalar physical compression of every local complex error. -/
theorem correctable_iff_all_local_scalar (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
    ∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, compressOperator (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) T =
        c • LinearMap.id := by
  rw [all_local_scalar_iff_pauli, correctable_iff_pauli_scalar HX HZ orth]
end
end CSSHilbert
