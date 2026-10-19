import FractionalDimension.ConcreteFamily

/-! Exact volume comparison for every original physical data site. The actual
surjective placement and its proved finite fibers provide both inequalities;
no extra qubits, size hypothesis, or covering premise is introduced. -/
namespace FractionalDimension.TannerPhysicalPlacement
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes

/-- Count every original point exactly once by its actual finite fiber. -/
theorem card_le_mul_of_finiteFiber_bound {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (nu : ℕ) (hnu : ∀ b, (finiteFiber f b).card ≤ nu) :
    Fintype.card A ≤ nu * Fintype.card B := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f
  calc
    Fintype.card A = ∑ b : B, (finiteFiber f b).card := by simpa [finiteFiber] using h.symm
    _ ≤ ∑ _b : B, nu := Finset.sum_le_sum (fun b _ => hnu b)
    _ = nu * Fintype.card B := by simp [Nat.mul_comm]

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

section Data
variable (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
local notation "C" => TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
include hu hv hr hz

/-- Every actual carrier cell is hit by an original physical qubit. -/
theorem exact_physical_card_lower (i0 : I) (j0 : J) :
    Fintype.card (IntegralSheet ell S) * S.length^2 ≤ Fintype.card (QSite C S.length) := by
  have h := Fintype.card_le_of_surjective (qubitPlacement S ell a b C)
    (exact_qubitPlacement_surjective S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0)
  simpa only [cell_card] using h

/-- The fixed explicit fiber bound controls all actual physical data sites. -/
theorem exact_physical_card_upper :
    Fintype.card (QSite C S.length) ≤
      (8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc) *
        Fintype.card (IntegralSheet ell S) * S.length^2 := by
  have h := card_le_mul_of_finiteFiber_bound (qubitPlacement S ell a b C)
    (8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc)
    (exact_physical_fiber_card_le S ell a b invI invJ u v r z hA hB hu hv hr hz)
  simpa only [cell_card, Nat.mul_assoc] using h

/-- The actual physical qubit count is between one and nu copies of carrier volume. -/
theorem exact_physical_card_bounds (i0 : I) (j0 : J) :
    Fintype.card (IntegralSheet ell S) * S.length^2 ≤ Fintype.card (QSite C S.length) ∧
    Fintype.card (QSite C S.length) ≤
      (8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc) *
        Fintype.card (IntegralSheet ell S) * S.length^2 :=
  ⟨exact_physical_card_lower S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0,
   exact_physical_card_upper S ell a b invI invJ u v r z hA hB hu hv hr hz⟩
end Data
end FractionalDimension.TannerPhysicalPlacement

namespace FractionalDimension.ConcreteFamily
open CarrierGeometry CarrierRouter TannerPlacement Subdivision LocalCodes
variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The same exact volume comparison holds for actualFamily.n at every index;
no balanced-growth or asymptotic assumption is needed for this finite identity. -/
theorem actualFamily_n_card_bounds
    (S : ℕ→SubdivisionData) (ell : ℕ) [∀ m, DecidableEq (IntegralSheet ell (S m))]
    (a : (m : ℕ)→I→IntegralSheet ell (S m)) (b : (m : ℕ)→J→IntegralSheet ell (S m))
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (i0 : I) (j0 : J) (m : ℕ) :
    Fintype.card (IntegralSheet ell (S m)) * (S m).length^2 ≤
      (actualFamily S ell a b invI invJ u v r z hA hB).n m ∧
    (actualFamily S ell a b invI invJ u v r z hA hB).n m ≤
      (8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc) *
        Fintype.card (IntegralSheet ell (S m)) * (S m).length^2 :=
  TannerPhysicalPlacement.exact_physical_card_bounds (S m) ell (a m) (b m)
    invI invJ u v r z hA hB hu hv hr hz i0 j0
end FractionalDimension.ConcreteFamily
