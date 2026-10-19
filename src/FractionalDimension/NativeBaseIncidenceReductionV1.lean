import FractionalDimension.NativeCenterOccurrenceReductionV1

/-! SOURCE_NOT_COMPILED. Original physical row occurrences, before Star or deduplication.
The remaining local center-multiplicity obligation is explicit in the intermediate result.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPhysicalPlacement Subdivision LocalCodes
noncomputable section

/-- Four genuine corners, with the actual bounded coordinates and quotient projection. -/
def cellCornerVertex {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) (s : Fin 2 × Fin 2) :
    CarrierVertex js encode :=
  carrierVertexMk encode c.sheet
    ⟨c.x.val + s.1.val, by have := c.x.isLt; have := s.1.isLt; omega⟩
    ⟨c.y.val + s.2.val, by have := c.y.isLt; have := s.2.isLt; omega⟩

def cellCornerVertices {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    Finset (CarrierVertex js encode) := by
  classical
  exact Finset.univ.image (cellCornerVertex encode c)

theorem cellCornerVertices_card_le_four {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    (cellCornerVertices encode c).card ≤ 4 := by
  classical
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
    (f := cellCornerVertex encode c)
  simpa only [cellCornerVertices, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h

theorem cellIncident_mem_cellCornerVertices {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (v : CarrierVertex js encode) (hv : CellIncident encode c v) :
    v ∈ cellCornerVertices encode c := by
  classical
  obtain ⟨X, Y, hc, heq⟩ := hv
  rcases hc with ⟨hx0, hx1, hy0, hy1⟩
  let s : Fin 2 := ⟨X.val - c.x.val, by omega⟩
  let t : Fin 2 := ⟨Y.val - c.y.val, by omega⟩
  have hx : (⟨c.x.val + s.val, by have := c.x.isLt; have := s.isLt; omega⟩ :
      Fin (js.prod + 1)) = X := by
    apply Fin.ext
    dsimp only [s]
    omega
  have hy : (⟨c.y.val + t.val, by have := c.y.isLt; have := t.isLt; omega⟩ :
      Fin (js.prod + 1)) = Y := by
    apply Fin.ext
    dsimp only [t]
    omega
  apply Finset.mem_image.mpr
  refine ⟨(s, t), Finset.mem_univ _, ?_⟩
  simpa only [cellCornerVertex, hx, hy] using heq

/-- This counts the original finite indices even if many rows have equal Pauli values. -/
theorem occurrence_card_le_four_mul_center_fiber {D H : Type*} [Fintype D]
    {b : ℕ} {js : List ℕ} (encode : H ≃ DigitWord b js.length)
    (center : D → CarrierVertex js encode) (c : Cell H js.prod) (T : Finset D) (A : ℕ)
    (hA : ∀ v, (finiteFiber center v).card ≤ A)
    (hsupport : ∀ i ∈ T, CellIncident encode c (center i)) : T.card ≤ 4 * A := by
  classical
  have hsub : T ⊆ (cellCornerVertices encode c).biUnion (finiteFiber center) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨center i,
      cellIncident_mem_cellCornerVertices encode c _ (hsupport i hi),
      (mem_finiteFiber _ _ _).mpr rfl⟩
  calc
    _ ≤ ((cellCornerVertices encode c).biUnion (finiteFiber center)).card := Finset.card_le_card hsub
    _ ≤ (cellCornerVertices encode c).card * A := by
      apply Finset.card_biUnion_le_card_mul
      intro v _
      exact hA v
    _ ≤ 4 * A := Nat.mul_le_mul_right A (cellCornerVertices_card_le_four encode c)

/-- Actual supported X/Z rows satisfy the four-corner bound, with no geometric certificate.
A is only the explicit intermediate actual center-fiber bound, still to be discharged. -/
theorem physical_active_occurrences_le_four_mul
    {I J U V R ZLoc : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
    (S : SubdivisionData) (ell : ℕ) [DecidableEq (IntegralSheet ell S)]
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hOrthA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hOrthB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (A : ℕ) :
    let C := TannerSubdivision.exactSquares a b invI invJ u v r z hOrthA hOrthB
    (∀ w, (finiteFiber (physicalCheckCenter S ell a b C) w).card ≤ A) →
    ∀ q : QSite C S.length,
      (Finset.univ.filter (fun w : PhysicalCheck C S.length =>
        physicalCheckEntry C S.length w q = 1)).card ≤ 4 * A := by
  classical
  dsimp only
  intro hA q
  apply occurrence_card_le_four_mul_center_fiber
    (integralPrefixEncoding ell S.ratios.length) _ (qubitPlacement S ell a b _ q) _ A hA
  intro w hw
  exact exact_physicalCheck_support S ell a b invI invJ u v r z hOrthA hOrthB hu hv hr hz
    w q (Finset.mem_filter.mp hw).2

end
end FractionalDimension.NativeCarrierCenterFibersV1
