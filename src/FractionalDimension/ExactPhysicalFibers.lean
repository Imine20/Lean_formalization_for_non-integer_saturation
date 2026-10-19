import FractionalDimension.PhysicalFiberCount
import FractionalDimension.TannerOccurrenceCount
import FractionalDimension.TannerEdgeCoverage

/-!
# Actual nonempty uniformly bounded physical Q(c) fibers

The exact sorted Tanner pairing supplies both face-edge coverage and the
uniform occurrence count. Combined with the genuine physical placement, this
proves the manuscript's physical fiber bounds without an assumed fiber map,
covering premise, or auxiliary background qubits.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

/-- Counting a square once costs at most its actual qubit-corner occurrences. -/
theorem incidentSquares_card_le_occurrences {X Q Z F : Type*} [Fintype F] [DecidableEq Q]
    (C : TannerSquares X Q Z F) (old : Q) :
    (incidentSquares C old).card ≤ Fintype.card (FaceOccurrence C old) := by
  classical
  let lift : incidentSquares C old → FaceOccurrence C old := fun r =>
    if h0 : C.q0 r.val=old then
      ⟨(r.val,0),by simpa only [qCorner,ite_true] using h0⟩
    else
      ⟨(r.val,1),by
        have h1 := ((mem_incidentSquares C old r.val).mp r.property).resolve_left h0
        simpa [qCorner] using h1⟩
  have hfirst (r : incidentSquares C old) : (lift r).val.1=r.val := by
    dsimp [lift]
    split_ifs <;> rfl
  have hinj : Function.Injective lift := by
    intro r s heq
    have h := congrArg (fun p : FaceOccurrence C old => p.val.1) heq
    dsimp only at h
    rw [hfirst r,hfirst s] at h
    exact Subtype.ext h
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift hinj

variable {I J U V R ZLoc : Type*}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- Uniform upper cardinality of every genuine physical carrier-cell fiber in
the exact matrix construction. The constant is independent of |G| and L. -/
theorem exact_physical_fiber_card_le (S : SubdivisionData) (ell : ℕ)
    [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : LocalCodes.RowsFullSupport u) (hv : LocalCodes.RowsFullSupport v)
    (hr : LocalCodes.RowsFullSupport r) (hz : LocalCodes.RowsFullSupport z)
    (target : Cell (IntegralSheet ell S) S.length) :
    (finiteFiber (qubitPlacement S ell a b
      (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB)) target).card ≤
      8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc := by
  let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
  let N := 4*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc
  have hcount : ∀ old, (incidentSquares C old).card≤N := by
    intro old
    exact (incidentSquares_card_le_occurrences C old).trans
      (TannerSubdivision.face_occurrence_card_le a b invI invJ u v r z hA hB old)
  have hOld : ∀ old, ∃ f, C.q0 f=old ∨ C.q1 f=old := by
    intro old
    obtain ⟨sq,hx,hz',hq⟩ := TannerSubdivision.every_orientation_square_occurs
      a b invI invJ u v r z hA hB hu hv hr hz old false false
    exact ⟨sq,hq⟩
  have hEdge : FaceEdgeCovered C := TannerSubdivision.exactSquares_faceEdgeCovered
    a b invI invJ u v r z hA hB hu hv hr hz
  have hodd : S.length%2=1 := by obtain ⟨k,hk⟩ := S.length_odd; omega
  have hbound := physicalPlacement_fiber_card_le S ell a b C hodd N hcount hOld hEdge target
  calc
    _ ≤ 2*N*Fintype.card I*Fintype.card J := hbound
    _ = _ := by dsimp [N]; ring

/-- Both physical Q(c) assertions hold for the actual sorted subdivision: every
cell receives existing data and every fiber has the same explicit finite bound. -/
theorem exact_physical_fibers_nonempty_bounded (S : SubdivisionData) (ell : ℕ)
    [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
    (hu : LocalCodes.RowsFullSupport u) (hv : LocalCodes.RowsFullSupport v)
    (hr : LocalCodes.RowsFullSupport r) (hz : LocalCodes.RowsFullSupport z)
    (i0 : I) (j0 : J) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hA hB
    Function.Surjective (qubitPlacement S ell a b C) ∧
      ∀ target, (finiteFiber (qubitPlacement S ell a b C) target).card ≤
        8*Fintype.card I*Fintype.card J*Fintype.card U*Fintype.card V*Fintype.card R*Fintype.card ZLoc := by
  exact ⟨exact_qubitPlacement_surjective S ell a b invI invJ u v r z hA hB hu hv hr hz i0 j0,
    exact_physical_fiber_card_le S ell a b invI invJ u v r z hA hB hu hv hr hz⟩

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.incidentSquares_card_le_occurrences
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_physical_fiber_card_le
#print axioms FractionalDimension.TannerPhysicalPlacement.exact_physical_fibers_nonempty_bounded