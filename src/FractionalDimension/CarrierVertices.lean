import FractionalDimension.CarrierQuotient

namespace FractionalDimension.CarrierGeometry

abbrev RawCarrierVertex (H : Type*) (L : ℕ) := H × Fin (L+1) × Fin (L+1)

/-- Vertices are identified only at the same coordinate through licensed walls. -/
def carrierVertexSetoid {H : Type*} {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) : Setoid (RawCarrierVertex H js.prod) where
  r p q := p.2=q.2 ∧ SheetCompatible js encode p.1 q.1 p.2.1.val p.2.2.val
  iseqv := {
    refl := fun p => ⟨rfl,sheetCompatible_refl js encode p.1 _ _⟩
    symm := by
      rintro p q ⟨hc,hs⟩
      refine ⟨hc.symm,?_⟩
      simpa only [←hc] using sheetCompatible_symm hs
    trans := by
      rintro p q r ⟨hpq,hpqS⟩ ⟨hqr,hqrS⟩
      refine ⟨hpq.trans hqr, sheetCompatible_trans hpqS ?_⟩
      simpa only [hpq] using hqrS
  }

abbrev CarrierVertex {H : Type*} {b : ℕ} (js : List ℕ)
    (encode : H ≃ DigitWord b js.length) := Quotient (carrierVertexSetoid js encode)

def carrierVertexMk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (X Y : Fin (js.prod+1)) :
    CarrierVertex js encode := Quotient.mk (carrierVertexSetoid js encode) (g,X,Y)

/-- Exact equality in the actual bounded vertex quotient. -/
theorem carrierVertexMk_eq_iff {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g h : H)
    (X Y X' Y' : Fin (js.prod+1)) :
    carrierVertexMk encode g X Y=carrierVertexMk encode h X' Y' ↔
      X=X' ∧ Y=Y' ∧ SheetCompatible js encode g h X.val Y.val := by
  change Quotient.mk _ (g,X,Y)=Quotient.mk _ (h,X',Y') ↔ _
  rw [Quotient.eq]
  change ((X,Y)=(X',Y') ∧ SheetCompatible js encode g h X.val Y.val) ↔ _
  simp only [Prod.mk.injEq,and_assoc]

/-- A carrier cell is incident to the class of one of its genuine corners. -/
def CellIncident {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (v : CarrierVertex js encode) : Prop :=
  ∃ X Y : Fin (js.prod+1),
    CornerOf c X.val Y.val ∧ carrierVertexMk encode c.sheet X Y=v

/-- The printed cell graph is exactly intersection of cell closures in the
actual licensed carrier-vertex quotient. -/
theorem cellGraph_adj_iff_common_vertex {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c d : Cell H js.prod) :
    (cellGraph js encode).Adj c d ↔
      c≠d ∧ ∃ v : CarrierVertex js encode, CellIncident encode c v ∧ CellIncident encode d v := by
  constructor
  · rintro ⟨hne,X,Y,hc,hd,hs⟩
    have hX : X<js.prod+1 := by have := c.x.isLt; rcases hc with ⟨_,h,_,_⟩; omega
    have hY : Y<js.prod+1 := by have := c.y.isLt; rcases hc with ⟨_,_,_,h⟩; omega
    let x : Fin (js.prod+1) := ⟨X,hX⟩
    let y : Fin (js.prod+1) := ⟨Y,hY⟩
    refine ⟨hne,carrierVertexMk encode c.sheet x y,⟨x,y,hc,rfl⟩,x,y,hd,?_⟩
    exact (carrierVertexMk_eq_iff encode d.sheet c.sheet x y x y).mpr
      ⟨rfl,rfl,sheetCompatible_symm hs⟩
  · rintro ⟨hne,v,⟨X,Y,hc,hcv⟩,⟨X',Y',hd,hdv⟩⟩
    obtain ⟨hx,hy,hs⟩ := (carrierVertexMk_eq_iff encode c.sheet d.sheet X Y X' Y').mp
      (hcv.trans hdv.symm)
    refine ⟨hne,X.val,Y.val,hc,?_,hs⟩
    simpa only [hx,hy] using hd

end FractionalDimension.CarrierGeometry
