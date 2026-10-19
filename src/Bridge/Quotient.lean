import Bridge.FixedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace CSSHilbert
variable {n : ℕ} (CX CZ : Submodule (ZMod 2) (Bits n))
abbrev K := perp CZ
abbrev restrictedX := CX.comap (perp CZ).subtype
noncomputable instance : Fintype (perp CZ) := Fintype.ofFinite _
abbrev Cosets := (perp CZ) ⧸ restrictedX CX CZ

/-- Restriction descends through the actual linear quotient. -/
noncomputable def descend (f : cosetCode CX CZ) : Cosets CX CZ → ℂ :=
  fun q => Quotient.liftOn q (fun x : perp CZ => f.val x.val) (by
    intro x y h
    have he : (Submodule.Quotient.mk x : Cosets CX CZ) = Submodule.Quotient.mk y :=
      Quotient.sound h
    have hm : x.val-y.val ∈ CX := (Submodule.Quotient.eq (restrictedX CX CZ)).mp he
    have hf := f.property.2 (x.val-y.val) hm y.val
    have heq : y.val + (x.val-y.val) = x.val := by abel
    rw [heq] at hf
    exact hf)

@[simp] theorem descend_mk (f : cosetCode CX CZ) (x : perp CZ) :
    descend CX CZ f (Submodule.Quotient.mk x) = f.val x.val := rfl

/-- Extension by zero is an actual vector of EuclideanSpace. -/
noncomputable def extend (h : CX ≤ perp CZ) (g : Cosets CX CZ → ℂ) : cosetCode CX CZ := by
  classical
  refine ⟨WithLp.toLp 2 (fun x => if hx : x ∈ perp CZ then
    g (Submodule.Quotient.mk ⟨x,hx⟩) else 0), ?_⟩
  constructor
  · intro x hx
    simp [hx]
  · intro a ha x
    change (if hx : x+a ∈ perp CZ then g (Submodule.Quotient.mk ⟨x+a,hx⟩) else 0) =
      (if hx : x ∈ perp CZ then g (Submodule.Quotient.mk ⟨x,hx⟩) else 0)
    by_cases hx : x ∈ perp CZ
    · have hxa := (perp CZ).add_mem hx (h ha)
      simp only [dif_pos hx, dif_pos hxa]
      congr 1
      apply (Submodule.Quotient.eq _).mpr
      change x+a-x ∈ CX
      simpa only [add_sub_cancel_left] using ha
    · have hxa : x+a ∉ perp CZ := by
        intro hh
        have hh' := (perp CZ).sub_mem hh (h ha)
        exact hx (by simpa using hh')
      simp only [dif_neg hx, dif_neg hxa]

/-- No dimension premise: constructed directly from amplitudes and quotient descent. -/
noncomputable def cosetEquiv (h : CX ≤ perp CZ) :
    cosetCode CX CZ ≃ₗ[ℂ] (Cosets CX CZ → ℂ) where
  toFun := descend CX CZ
  invFun := extend CX CZ h
  left_inv f := by
    classical
    apply Subtype.ext
    ext x
    change (if hx : x ∈ perp CZ then _ else 0) = f.val x
    split_ifs with hx
    · rfl
    · exact (f.property.1 x hx).symm
  right_inv g := by
    classical
    funext q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change (if hx : x.val ∈ perp CZ then _ else 0) = _
      simp only [dif_pos x.property]
  map_add' f g := by
    funext q
    induction q using Submodule.Quotient.induction_on with
    | H x => rfl
  map_smul' c f := by
    funext q
    induction q using Submodule.Quotient.induction_on with
    | H x => rfl

/-- Physical complex dimension follows from the explicit equivalence. -/
theorem physicalDimension (h : CX ≤ perp CZ) :
    Module.finrank ℂ (cosetCode CX CZ) = Nat.card (Cosets CX CZ) := by
  letI := Fintype.ofFinite (Cosets CX CZ)
  rw [(cosetEquiv CX CZ h).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- A concrete nonzero code vector, including the zero-qubit case. -/
theorem code_nontrivial (h : CX ≤ perp CZ) : Nontrivial (cosetCode CX CZ) :=
  (cosetEquiv CX CZ h).toEquiv.nontrivial
end CSSHilbert
