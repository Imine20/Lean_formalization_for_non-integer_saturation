import FractionalDimension.TannerFullSupport

namespace FractionalDimension.LocalCodes

/-- A genuine matrix of exactly dim(C) original coordinate rows can be chosen
from support-minimal words. The basis and its full span are constructed. -/
theorem exists_minimal_basis_rows {n : ℕ}
    (C : Submodule F2 (Fin n→F2)) :
    ∃ u : Fin (Module.finrank F2 C)→Fin n→F2,
      Submodule.span F2 (Set.range u)=C ∧ ∀ i, SupportMinimal.IsMinimal C (u i) := by
  classical
  obtain ⟨s,hs,b,hb⟩ := SupportMinimal.exists_minimal_basis C
  letI : Fintype s := hs.fintype
  let e : Fin (Module.finrank F2 C)≃s := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b)
  let u : Fin (Module.finrank F2 C)→Fin n→F2 := fun i => (b (e i)).val
  refine ⟨u,?_,fun i => hb (e i)⟩
  have himage : C.subtype '' Set.range b=Set.range u := by
    ext w
    constructor
    · rintro ⟨c,⟨i,rfl⟩,rfl⟩
      exact ⟨e.symm i,by simp only [u,Equiv.apply_symm_apply]; rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨b (e i),⟨e i,rfl⟩,rfl⟩
  have hmap : Submodule.map C.subtype (Submodule.span F2 (Set.range b))=
      Submodule.span F2 (C.subtype '' Set.range b) := Submodule.map_span _ _
  rw [b.span_eq,Submodule.map_subtype_top,himage] at hmap
  exact hmap.symm

/-- When the actual code has full support, the constructed minimal basis
contains a row equal to one at every coordinate. -/
theorem exists_full_support_minimal_basis_rows {n : ℕ}
    (C : Submodule F2 (Fin n→F2)) (hfull : FullSupport C) :
    ∃ u : Fin (Module.finrank F2 C)→Fin n→F2,
      Submodule.span F2 (Set.range u)=C ∧
      (∀ i, SupportMinimal.IsMinimal C (u i)) ∧ RowsFullSupport u := by
  obtain ⟨u,hspan,hmin⟩ := exists_minimal_basis_rows C
  exact ⟨u,hspan,hmin,rowsFullSupport_of_span C u hspan hfull⟩

end FractionalDimension.LocalCodes