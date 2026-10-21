import CarrierUnitMesh.Reachability

/-! Literal coarse unit mesh on the ORIGINAL licensed carrier quotient.
Floor and doubling are defined on actual quotient representatives and proved
well defined. Candidate source only; no native acceptance is claimed. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type*} {b : ℕ} {js : List ℕ}

def coarseUnitGraph (js : List ℕ) (e : H ≃ DigitWord b js.length) :
    SimpleGraph (CarrierVertex js e) where
  Adj v w := ∃ g : H, ∃ X Y X' Y' : Fin (js.prod+1),
    carrierVertexMk e g X Y=v ∧ carrierVertexMk e g X' Y'=w ∧
      UnitStep X.val Y.val X'.val Y'.val
  symm := by
    constructor
    rintro v w ⟨g,X,Y,X',Y',hv,hw,hs⟩
    exact ⟨g,X',Y',X,Y,hw,hv,unitStep_symm hs⟩
  loopless := by
    constructor
    rintro v ⟨g,X,Y,X',Y',hv,hw,hs⟩
    obtain ⟨hX,hY,_⟩ := (carrierVertexMk_eq_iff e g g X Y X' Y').mp (hv.trans hw.symm)
    have hx := congrArg Fin.val hX
    have hy := congrArg Fin.val hY
    unfold UnitStep at hs
    omega

theorem coarse_same_sheet_unit_adj (e : H ≃ DigitWord b js.length) (g : H)
    (X Y X' Y' : Fin (js.prod+1)) (h : UnitStep X.val Y.val X'.val Y'.val) :
    (coarseUnitGraph js e).Adj (carrierVertexMk e g X Y) (carrierVertexMk e g X' Y') :=
  ⟨g,X,Y,X',Y',rfl,rfl,h⟩

def floorFin {L : ℕ} (X : Fin (2*L+1)) : Fin (L+1) :=
  ⟨X.val/2,by have := X.isLt; omega⟩

theorem floorFin_twiceFin {L : ℕ} (X : Fin (L+1)) :
    floorFin (twiceFin X)=X := by
  apply Fin.ext
  dsimp [floorFin,twiceFin]
  omega

theorem refinedCompatible_floor (e : H ≃ DigitWord b js.length)
    {g h : H} {X Y : ℕ} (hs : RefinedCompatible js e g h X Y) :
    SheetCompatible js e g h (X/2) (Y/2) := by
  intro i hx hy
  apply hs i
  · rintro ⟨t,ht,he⟩
    apply hx
    have hf : X/2=t := by omega
    simpa only [hf] using ht
  · rintro ⟨t,ht,he⟩
    apply hy
    have hf : Y/2=t := by omega
    simpa only [hf] using ht

theorem refinedCompatible_twice_iff (e : H ≃ DigitWord b js.length)
    (g h : H) (X Y : ℕ) :
    RefinedCompatible js e g h (2*X) (2*Y) ↔ SheetCompatible js e g h X Y := by
  constructor
  · intro hs i hx hy
    apply hs i
    · intro hf
      exact hx ((refinedGate_twice js i X).mp hf)
    · intro hf
      exact hy ((refinedGate_twice js i Y).mp hf)
  · intro hs i hx hy
    exact hs i (fun h => hx ((refinedGate_twice js i X).mpr h))
      (fun h => hy ((refinedGate_twice js i Y).mpr h))

/-- The true floor map is licensed by a proved one-way compatibility implication. -/
def floorVertex (e : H ≃ DigitWord b js.length) : RefinedVertex js e → CarrierVertex js e :=
  Quotient.lift (fun p : RefinedRaw H js.prod =>
    carrierVertexMk e p.1 (floorFin p.2.1) (floorFin p.2.2)) (by
      rintro ⟨g,X,Y⟩ ⟨h,X',Y'⟩ hpq
      change (X,Y)=(X',Y') ∧ RefinedCompatible js e g h X.val Y.val at hpq
      obtain ⟨hxy,hs⟩ := hpq
      have hx : X=X' := congrArg Prod.fst hxy
      have hy : Y=Y' := congrArg Prod.snd hxy
      subst X'
      subst Y'
      exact (carrierVertexMk_eq_iff e g h _ _ _ _).mpr
        ⟨rfl,rfl,refinedCompatible_floor e hs⟩)

@[simp] theorem floorVertex_mk (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (2*js.prod+1)) :
    floorVertex e (refinedMk e g X Y)=carrierVertexMk e g (floorFin X) (floorFin Y) := rfl

/-- Doubling uses equivalence of the coarse license and the even-coordinate license. -/
def doubleVertex (e : H ≃ DigitWord b js.length) : CarrierVertex js e → RefinedVertex js e :=
  Quotient.lift (fun p : RawCarrierVertex H js.prod =>
    refinedMk e p.1 (twiceFin p.2.1) (twiceFin p.2.2)) (by
      rintro ⟨g,X,Y⟩ ⟨h,X',Y'⟩ hpq
      change (X,Y)=(X',Y') ∧ SheetCompatible js e g h X.val Y.val at hpq
      obtain ⟨hxy,hs⟩ := hpq
      have hx : X=X' := congrArg Prod.fst hxy
      have hy : Y=Y' := congrArg Prod.snd hxy
      subst X'
      subst Y'
      exact (refinedMk_eq_iff e g h _ _ _ _).mpr
        ⟨rfl,rfl,(refinedCompatible_twice_iff e g h X.val Y.val).mpr hs⟩)

@[simp] theorem doubleVertex_mk (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (js.prod+1)) :
    doubleVertex e (carrierVertexMk e g X Y)=refinedMk e g (twiceFin X) (twiceFin Y) := rfl

@[simp] theorem floor_doubleVertex (e : H ≃ DigitWord b js.length)
    (v : CarrierVertex js e) : floorVertex e (doubleVertex e v)=v := by
  refine Quotient.inductionOn v ?_
  rintro ⟨g,X,Y⟩
  change carrierVertexMk e g (floorFin (twiceFin X)) (floorFin (twiceFin Y))=
    carrierVertexMk e g X Y
  rw [floorFin_twiceFin,floorFin_twiceFin]

theorem doubleVertex_injective (e : H ≃ DigitWord b js.length) :
    Function.Injective (doubleVertex e) := by
  intro v w h
  have hh := congrArg (floorVertex e) h
  simpa only [floor_doubleVertex] using hh

theorem floorVertex_surjective (e : H ≃ DigitWord b js.length) :
    Function.Surjective (floorVertex e) := by
  intro v
  exact ⟨doubleVertex e v,floor_doubleVertex e v⟩

theorem sheet_nonempty_of_coarse_vertex (e : H ≃ DigitWord b js.length)
    (v : CarrierVertex js e) : Nonempty H := by
  refine Quotient.inductionOn v ?_
  rintro ⟨g,X,Y⟩
  exact ⟨g⟩

theorem unitStep_floor {X Y X' Y' : ℕ} (h : UnitStep X Y X' Y') :
    ((X/2=X'/2) ∧ (Y/2=Y'/2)) ∨ UnitStep (X/2) (Y/2) (X'/2) (Y'/2) := by
  unfold UnitStep at *
  omega

/-- Every genuine fine edge projects to equality or a genuine coarse unit edge. -/
theorem floorVertex_adj_or_eq (e : H ≃ DigitWord b js.length)
    {v w : RefinedVertex js e} (h : (refinedUnitGraph js e).Adj v w) :
    floorVertex e v=floorVertex e w ∨ (coarseUnitGraph js e).Adj (floorVertex e v) (floorVertex e w) := by
  obtain ⟨g,X,Y,X',Y',hv,hw,hs⟩ := h
  rw [←hv,←hw]
  simp only [floorVertex_mk]
  rcases unitStep_floor hs with ⟨hx,hy⟩ | hstep
  · apply Or.inl
    exact (carrierVertexMk_eq_iff e g g _ _ _ _).mpr
      ⟨Fin.ext hx,Fin.ext hy,sheetCompatible_refl js e g _ _⟩
  · exact Or.inr (coarse_same_sheet_unit_adj e g _ _ _ _ hstep)

end
end FractionalDimension.CarrierUnitMesh
