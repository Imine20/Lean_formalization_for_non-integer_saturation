import CarrierUnitMesh.Reachability

/-! Exact nine-point enumeration of every incident-cell projection fiber.
No finiteness, degree, weight, or regularity certificate is assumed. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
variable {H : Type*} {b : ℕ} {js : List ℕ}

def cellGridX {L : ℕ} (c : Cell H L) (u : Fin 3) : Fin (2*L+1) :=
  ⟨2*c.x.val+u.val,by have := c.x.isLt; have := u.isLt; omega⟩

def cellGridY {L : ℕ} (c : Cell H L) (u : Fin 3) : Fin (2*L+1) :=
  ⟨2*c.y.val+u.val,by have := c.y.isLt; have := u.isLt; omega⟩

def cellGridPoint (e : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (p : Fin 3 × Fin 3) : RefinedVertex js e :=
  refinedMk e c.sheet (cellGridX c p.1) (cellGridY c p.2)

def incidentGrid (e : H ≃ DigitWord b js.length) (c : Cell H js.prod) :
    Finset (RefinedVertex js e) := by
  classical
  exact Finset.univ.image (cellGridPoint e c)

theorem fineIncident_gridPoint (e : H ≃ DigitWord b js.length)
    (c : Cell H js.prod) (p : Fin 3 × Fin 3) :
    FineIncident e c (cellGridPoint e c p) := by
  refine ⟨cellGridX c p.1,cellGridY c p.2,?_,?_,?_,?_,rfl⟩ <;>
    dsimp [cellGridX,cellGridY] <;> have hx := p.1.isLt <;>
    have hy := p.2.isLt <;> omega

theorem mem_incidentGrid_iff (e : H ≃ DigitWord b js.length)
    (c : Cell H js.prod) (v : RefinedVertex js e) :
    v ∈ incidentGrid e c ↔ FineIncident e c v := by
  classical
  constructor
  · intro hv
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hv
    simpa only [hp] using fineIncident_gridPoint e c p
  · rintro ⟨X,Y,hcx,hcx',hcy,hcy',hcv⟩
    let dx : Fin 3 := ⟨X.val-2*c.x.val,by omega⟩
    let dy : Fin 3 := ⟨Y.val-2*c.y.val,by omega⟩
    have hx : cellGridX c dx=X := by
      apply Fin.ext
      dsimp [cellGridX,dx]
      omega
    have hy : cellGridY c dy=Y := by
      apply Fin.ext
      dsimp [cellGridY,dy]
      omega
    refine Finset.mem_image.mpr ⟨(dx,dy),Finset.mem_univ _,?_⟩
    change refinedMk e c.sheet (cellGridX c dx) (cellGridY c dy)=v
    simpa only [hx,hy] using hcv

theorem card_incidentGrid_le_nine (e : H ≃ DigitWord b js.length)
    (c : Cell H js.prod) : (incidentGrid e c).card ≤ 9 := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin 3 × Fin 3)).card := Finset.card_image_le
    _ = 9 := by simp

def incidentFiber (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) : Finset (RefinedVertex S.ratios e) := by
  classical
  exact (incidentGrid e c).filter (fun v => incidentCell S e v=c)

theorem mem_incidentFiber_iff (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length)
    (v : RefinedVertex S.ratios e) :
    v ∈ incidentFiber S e c ↔ incidentCell S e v=c := by
  classical
  change v ∈ (incidentGrid e c).filter (fun w => incidentCell S e w=c) ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hv
    refine ⟨(mem_incidentGrid_iff e c v).mpr ?_,hv⟩
    simpa only [hv] using incidentCell_spec S e v

theorem card_incidentFiber_le_nine (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length) :
    (incidentFiber S e c).card ≤ 9 := by
  classical
  exact (Finset.card_filter_le (incidentGrid e c) _).trans (card_incidentGrid_le_nine e c)

theorem incidentCell_fiber_finite (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length) :
    Set.Finite {v : RefinedVertex S.ratios e | incidentCell S e v=c} := by
  apply (incidentFiber S e c).finite_toSet.subset
  intro v hv
  exact (mem_incidentFiber_iff S e c v).mpr hv

theorem finset_incidentCell_fiber_card_le_nine (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) (c : Cell H S.length)
    (t : Finset (RefinedVertex S.ratios e)) (ht : ∀ v ∈ t, incidentCell S e v=c) :
    t.card ≤ 9 := by
  apply (Finset.card_le_card ?_).trans (card_incidentFiber_le_nine S e c)
  intro v hv
  exact (mem_incidentFiber_iff S e c v).mpr (ht v hv)

end
end FractionalDimension.CarrierUnitMesh
