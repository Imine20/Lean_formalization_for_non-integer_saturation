import FractionalDimension.TannerSubdivisionFibers

/-!
# The exact occurrence-labeled Tanner odd-square subdivision matrices

This construction keeps the original group endpoint and occurrence label in
every shared left-right edge ID. Pairing is sorted by the same finite old-qubit
labels used by TannerSeed.faceVector. All fiber parities are proved from local
duality; no subdivided commutation or LLWH conclusion is an input.
-/

namespace FractionalDimension.TannerSubdivision

open TannerSeed TannerSubdivisionFibers Subdivision

variable {G I J U V R ZLoc : Type*}

def edgeEndpoint (x : Bool × G × U × V) (y : Bool × G × R × ZLoc) : G :=
  if x.1 then y.2.1 else x.2.1

/-- A shared edge ID explicitly keeps its old group endpoint and occurrence index. -/
def fullSharedEdgeTag (x : Bool × G × U × V) (y : Bool × G × R × ZLoc)
    (f : Face G I J) : Sum (G × I) (G × J) :=
  Sum.map (fun i => (edgeEndpoint x y, i)) (fun j => (edgeEndpoint x y, j))
    (sharedEdgeTag x y f)

theorem fullSharedEdgeTag_inl_iff
    (x : Bool × G × U × V) (y : Bool × G × R × ZLoc)
    (f : Face G I J) (g : G) (i : I) :
    fullSharedEdgeTag x y f = Sum.inl (g, i) ↔
      edgeEndpoint x y = g ∧ sharedEdgeTag x y f = Sum.inl i := by
  cases he : sharedEdgeTag x y f <;> simp [fullSharedEdgeTag, he]

theorem fullSharedEdgeTag_inr_iff
    (x : Bool × G × U × V) (y : Bool × G × R × ZLoc)
    (f : Face G I J) (g : G) (j : J) :
    fullSharedEdgeTag x y f = Sum.inr (g, j) ↔
      edgeEndpoint x y = g ∧ sharedEdgeTag x y f = Sum.inr j := by
  cases he : sharedEdgeTag x y f <;> simp [fullSharedEdgeTag, he]

variable [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every full original LR-edge ID has a proved even binary overlap. -/
theorem full_shared_edge_dot_zero
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (x : Bool × G × U × V) (y : Bool × G × R × ZLoc)
    (e : Sum (G × I) (G × J)) :
    (∑ f : Face G I J, if fullSharedEdgeTag x y f = e then
      xEntry a b invI invJ u v x f * zEntry a b invI invJ r z y f else 0) = 0 := by
  cases e with
  | inl gi =>
    rcases gi with ⟨g, i⟩
    simp_rw [fullSharedEdgeTag_inl_iff]
    by_cases hg : edgeEndpoint x y = g
    · simpa only [hg, true_and] using
        shared_edge_dot_zero a b invI invJ u v r z hA hB x y (Sum.inl i)
    · simp [hg]
  | inr gj =>
    rcases gj with ⟨g, j⟩
    simp_rw [fullSharedEdgeTag_inr_iff]
    by_cases hg : edgeEndpoint x y = g
    · simpa only [hg, true_and] using
        shared_edge_dot_zero a b invI invJ u v r z hA hB x y (Sum.inr j)
    · simp [hg]

theorem full_shared_edge_card_even
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (x : Bool × G × U × V) (y : Bool × G × R × ZLoc)
    (e : Sum (G × I) (G × J)) :
    Even (Fintype.card (FiberCommon
      (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) fullSharedEdgeTag x y e)) :=
  fiber_card_even_of_dot_zero _ _ _ x y e
    (full_shared_edge_dot_zero a b invI invJ u v r z hA hB x y e)

/-- The old-qubit sorting order is exactly its already-used finite Pauli label. -/
noncomputable def faceLabelOrder : LinearOrder (Face G I J) :=
  LinearOrder.lift' (Fintype.equivFin (Face G I J)) (Fintype.equivFin (Face G I J)).injective

abbrev SquareID
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2) :=
  EdgewiseFaceIndex (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) fullSharedEdgeTag

/-- The manuscript's explicitly specified, edgewise consecutive Tanner squares. -/
noncomputable def exactSquares
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0) :
    TannerSquares (Bool × G × U × V) (Face G I J) (Bool × G × R × ZLoc)
      (SquareID a b invI invJ u v r z) := by
  letI : LinearOrder (Face G I J) := faceLabelOrder
  exact edgewiseSquares (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
    fullSharedEdgeTag (full_shared_edge_card_even a b invI invJ u v r z hA hB)

/-- The original four IDs and their sorted pair position determine each face. -/
theorem exactSquares_sorted
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (f : SquareID a b invI invJ u v r z) :
    Fintype.equivFin (Face G I J) ((exactSquares a b invI invJ u v r z hA hB).q0 f) <
      Fintype.equivFin (Face G I J) ((exactSquares a b invI invJ u v r z hA hB).q1 f) := by
  letI : LinearOrder (Face G I J) := faceLabelOrder
  exact edgewiseSquares_q0_lt_q1 _ _ _ _ f

/-- The actual deduplicated X matrix after old-ID and incidence-ID gluing. -/
noncomputable def physicalXMatrix
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0) (L : ℕ) :=
  HXsub (exactSquares a b invI invJ u v r z hA hB) L

/-- The actual deduplicated Z matrix on the same physical qubits. -/
noncomputable def physicalZMatrix
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0) (L : ℕ) :=
  HZsub (exactSquares a b invI invJ u v r z hA hB) L

end FractionalDimension.TannerSubdivision
