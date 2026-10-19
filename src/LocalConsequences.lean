import LocalCompression
import Bridge.ExtendedDistance
import Mathlib.Analysis.InnerProductSpace.Adjoint
namespace CSSHilbert
noncomputable section
open scoped BigOperators
open FractionalDimension
variable {n : ℕ}

@[simp] theorem X_adjoint (a : Bits n) : (X a).adjoint = X a := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  have hx : X a (X a g) = g := LinearMap.congr_fun (X_involution a) g
  simpa only [hx] using X_inner a f (X a g)

@[simp] theorem Z_adjoint (a : Bits n) : (Z a).adjoint = Z a := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  have hx : Z a (Z a g) = g := LinearMap.congr_fun (Z_involution a) g
  simpa only [hx] using Z_inner a f (Z a g)

theorem supported_id (R : Finset (Fin n)) :
    OperatorSupported (LinearMap.id : Module.End ℂ (Hilbert n)) R := by
  intro i hi
  simp

theorem supported_comp (T U : Module.End ℂ (Hilbert n)) (R : Finset (Fin n))
    (hT : OperatorSupported T R) (hU : OperatorSupported U R) :
    OperatorSupported (T.comp U) R := by
  intro i hi
  constructor
  · calc
      (X _).comp (T.comp U) = ((X _).comp T).comp U := rfl
      _ = (T.comp (X _)).comp U := by rw [(hT i hi).1]
      _ = T.comp ((X _).comp U) := rfl
      _ = T.comp (U.comp (X _)) := by rw [(hU i hi).1]
      _ = (T.comp U).comp (X _) := rfl
  · calc
      (Z _).comp (T.comp U) = ((Z _).comp T).comp U := rfl
      _ = (T.comp (Z _)).comp U := by rw [(hT i hi).2]
      _ = T.comp ((Z _).comp U) := rfl
      _ = T.comp (U.comp (Z _)) := by rw [(hU i hi).2]
      _ = (T.comp U).comp (Z _) := rfl

theorem supported_adjoint (T : Module.End ℂ (Hilbert n)) (R : Finset (Fin n))
    (hT : OperatorSupported T R) : OperatorSupported T.adjoint R := by
  intro i hi
  constructor
  · have he := congrArg (fun A : Module.End ℂ (Hilbert n) => A.adjoint) (hT i hi).1
    simpa using he.symm
  · have he := congrArg (fun A : Module.End ℂ (Hilbert n) => A.adjoint) (hT i hi).2
    simpa using he.symm

/-- The full local-error Knill--Laflamme products criterion, without a recovery claim. -/
theorem local_products_iff_scalar (CX CZ : Submodule (ZMod 2) (Bits n))
    (R : Finset (Fin n)) :
    (∀ T U : Module.End ℂ (Hilbert n), OperatorSupported T R → OperatorSupported U R →
      ∃ c : ℂ, compressOperator CX CZ (T.adjoint.comp U) = c • LinearMap.id) ↔
    (∀ T : Module.End ℂ (Hilbert n), OperatorSupported T R →
      ∃ c : ℂ, compressOperator CX CZ T = c • LinearMap.id) := by
  constructor
  · intro h T hT
    simpa using h LinearMap.id T (supported_id R) hT
  · intro h T U hT hU
    exact h _ (supported_comp _ _ R (supported_adjoint _ R hT) hU)

variable {xChecks zChecks : ℕ}
variable (HX : Matrix (Fin xChecks) (Fin n) F2)
  (HZ : Matrix (Fin zChecks) (Fin n) F2) (orth : HX * HZ.transpose = 0)

theorem correctable_iff_local_products (R : Finset (Fin n)) :
    (CSSMatrices.toBinaryStabilizer HX HZ orth).Correctable R ↔
    ∀ T U : Module.End ℂ (Hilbert n), OperatorSupported T R → OperatorSupported U R →
      ∃ c : ℂ, compressOperator (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ)
        (T.adjoint.comp U) = c • LinearMap.id := by
  rw [local_products_iff_scalar, correctable_iff_all_local_scalar HX HZ orth]

/-- Minimum size of a region supporting a physically undetectable arbitrary operator. -/
def localOperatorDistance : WithTop ℕ := sInf {w | ∃ R : Finset (Fin n),
  ∃ T : Module.End ℂ (Hilbert n), OperatorSupported T R ∧
    (¬∃ c : ℂ, compressOperator (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) T =
      c • LinearMap.id) ∧ (R.card : WithTop ℕ) = w}

/-- General-operator detection distance equals the producer's actual Pauli distance. -/
theorem localOperatorDistance_eq_quantumDistance :
    localOperatorDistance HX HZ = quantumDistance HX HZ := by
  classical
  apply le_antisymm
  · apply le_sInf
    rintro w ⟨p,hp,rfl⟩
    let R := Finset.univ.filter (nonidentityAt p)
    have hs : Supported p R := by
      intro i hi
      have hn : ¬nonidentityAt p i := by simpa [R] using hi
      simpa [nonidentityAt] using hn
    exact sInf_le ⟨R,P p.1 p.2,(pauli_supported_iff _ _ _).mpr hs,hp,rfl⟩
  · apply le_sInf
    rintro w ⟨R,T,hT,hn,rfl⟩
    have hp : ∃ p : Pauli n, Supported p R ∧
        ¬∃ c : ℂ, compression (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) p.1 p.2 =
          c • LinearMap.id := by
      by_contra h
      apply hn
      apply (all_local_scalar_iff_pauli _ _ R).mpr _ T hT
      intro p hs
      by_contra hnP
      exact h ⟨p,hs,hnP⟩
    obtain ⟨p,hs,hp⟩ := hp
    have hq : quantumDistance HX HZ ≤ (pauliWeight p : WithTop ℕ) := sInf_le ⟨p,hp,rfl⟩
    exact hq.trans (WithTop.coe_le_coe.mpr (pauliWeight_le_card_of_supported hs))
end
end CSSHilbert
