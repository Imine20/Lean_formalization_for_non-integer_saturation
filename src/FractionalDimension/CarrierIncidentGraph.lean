import FractionalDimension.CarrierVertices
import FractionalDimension.StarCompletion

namespace FractionalDimension.CarrierGeometry

theorem every_cell_incident {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    ∃ v : CarrierVertex js encode, CellIncident encode c v := by
  let X : Fin (js.prod+1) := ⟨c.x.val,Nat.lt_succ_of_lt c.x.isLt⟩
  let Y : Fin (js.prod+1) := ⟨c.y.val,Nat.lt_succ_of_lt c.y.isLt⟩
  refine ⟨carrierVertexMk encode c.sheet X Y,X,Y,?_,rfl⟩
  exact ⟨le_rfl,Nat.le_succ _,le_rfl,Nat.le_succ _⟩

/-- Closure-intersection adjacency is the same actual cell graph. -/
theorem intersectionGraph_cellIncident {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) :
    GeneratingPresentation.intersectionGraph (CellIncident encode)=cellGraph js encode := by
  ext c d
  exact (cellGraph_adj_iff_common_vertex encode c d).symm

end FractionalDimension.CarrierGeometry
