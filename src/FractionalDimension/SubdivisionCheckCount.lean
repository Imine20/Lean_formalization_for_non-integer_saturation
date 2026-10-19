import FractionalDimension.SubdivisionQubitCount

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

theorem rawKey_checkInterior (C : TannerSquares X Q Z F) (L b : ℕ)
    (f : F) (u v : CountCoord L b) :
    rawKey C L (.face f (u.val,v.val)) = .interior f u.val v.val := by
  exact strict_interior_key C L f _ _ u.property.1 v.property.1
    u.property.2.1 v.property.2.1

/-- Original incidence IDs, with no face copies on shared boundaries. -/
abbrev XCheckForm (C : TannerSquares X Q Z F) (L : ℕ) :=
  X ⊕ (XEdge C × CountCoord L 0) ⊕ (F × (CountCoord L 0 × CountCoord L 0))

noncomputable def xCheckSite (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : XCheckForm C L → XSite C L
  | .inl v => ⟨site C L (.oldX v), rfl⟩
  | .inr (.inl (e,t)) => ⟨site C L (.xEdge e t.val), by
      simp [level_site, rawKey, keyLevel, ne_of_gt t.property.1,
        ne_of_lt t.property.2.1, t.property.2.2]⟩
  | .inr (.inr (f,u,v)) => ⟨site C L (.face f (u.val,v.val)), by
      rw [level_face_site C L hodd]
      simp [gridLevel, u.property.2.2, v.property.2.2]⟩

theorem xCheckSite_injective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : Function.Injective (xCheckSite C L hodd) := by
  intro a b h
  have hk := congrArg (fun w : XSite C L => siteKey C L w.val) h
  rcases a with a | ⟨e,t⟩ | ⟨f,u,v⟩ <;>
    rcases b with b | ⟨d,r⟩ | ⟨g,w,y⟩
  all_goals
    simp only [xCheckSite, Subtype.coe_mk, siteKey_site, rawKey_xCount, rawKey_checkInterior] at hk
    try { change VertexKey.oldX _ = VertexKey.oldX _ at hk }
    try { contradiction }
  · exact congrArg Sum.inl (VertexKey.oldX.inj hk)
  · obtain ⟨h1,h2,h3⟩ := VertexKey.xEdge.inj hk
    have he : e = d := Subtype.ext (Prod.ext h1 h2)
    have ht : t = r := Subtype.ext (Fin.ext h3)
    subst d; subst r; rfl
  · obtain ⟨h1,h2,h3⟩ := VertexKey.interior.inj hk
    have hu : u = w := Subtype.ext (Fin.ext h2)
    have hv : v = y := Subtype.ext (Fin.ext h3)
    subst g; subst w; subst y; rfl

theorem xCheckSite_surjective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : Function.Surjective (xCheckSite C L hodd) := by
  intro w
  rcases xSite_normal_form C L hodd w with ⟨v,h⟩ | ⟨e,t,h0,hL,hp,h⟩ |
    ⟨f,p,hs,hu,hv,h⟩
  · exact ⟨.inl v, Subtype.ext h.symm⟩
  · exact ⟨.inr (.inl (e,⟨t,h0,hL,hp⟩)), Subtype.ext h.symm⟩
  · exact ⟨.inr (.inr (f,⟨p.1,hs.1,hs.2.1,hu⟩,
      ⟨p.2,hs.2.2.1,hs.2.2.2,hv⟩)), Subtype.ext h.symm⟩

/-- Bijection onto the actual frozen quotient subtype. -/
noncomputable def xCheckEquiv (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : XCheckForm C L ≃ XSite C L :=
  Equiv.ofBijective (xCheckSite C L hodd)
    ⟨xCheckSite_injective C L hodd, xCheckSite_surjective C L hodd⟩

/-- Original incidence IDs, with no face copies on shared boundaries. -/
abbrev ZCheckForm (C : TannerSquares X Q Z F) (L : ℕ) :=
  Z ⊕ (ZEdge C × CountCoord L 0) ⊕ (F × (CountCoord L 1 × CountCoord L 1))

noncomputable def zCheckSite (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : ZCheckForm C L → ZSite C L
  | .inl v => ⟨site C L (.oldZ v), rfl⟩
  | .inr (.inl (e,t)) => ⟨site C L (.zEdge e t.val), by
      simp [level_site, rawKey, keyLevel, ne_of_gt t.property.1,
        ne_of_lt t.property.2.1, t.property.2.2]⟩
  | .inr (.inr (f,u,v)) => ⟨site C L (.face f (u.val,v.val)), by
      rw [level_face_site C L hodd]
      simp [gridLevel, u.property.2.2, v.property.2.2]⟩

theorem zCheckSite_injective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : Function.Injective (zCheckSite C L hodd) := by
  intro a b h
  have hk := congrArg (fun w : ZSite C L => siteKey C L w.val) h
  rcases a with a | ⟨e,t⟩ | ⟨f,u,v⟩ <;>
    rcases b with b | ⟨d,r⟩ | ⟨g,w,y⟩
  all_goals
    simp only [zCheckSite, Subtype.coe_mk, siteKey_site, rawKey_zCount, rawKey_checkInterior] at hk
    try { change VertexKey.oldZ _ = VertexKey.oldZ _ at hk }
    try { contradiction }
  · exact congrArg Sum.inl (VertexKey.oldZ.inj hk)
  · obtain ⟨h1,h2,h3⟩ := VertexKey.zEdge.inj hk
    have he : e = d := Subtype.ext (Prod.ext h1 h2)
    have ht : t = r := Subtype.ext (Fin.ext h3)
    subst d; subst r; rfl
  · obtain ⟨h1,h2,h3⟩ := VertexKey.interior.inj hk
    have hu : u = w := Subtype.ext (Fin.ext h2)
    have hv : v = y := Subtype.ext (Fin.ext h3)
    subst g; subst w; subst y; rfl

theorem zCheckSite_surjective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : Function.Surjective (zCheckSite C L hodd) := by
  intro w
  rcases zSite_normal_form C L hodd w with ⟨v,h⟩ | ⟨e,t,h0,hL,hp,h⟩ |
    ⟨f,p,hs,hu,hv,h⟩
  · exact ⟨.inl v, Subtype.ext h.symm⟩
  · exact ⟨.inr (.inl (e,⟨t,h0,hL,hp⟩)), Subtype.ext h.symm⟩
  · exact ⟨.inr (.inr (f,⟨p.1,hs.1,hs.2.1,hu⟩,
      ⟨p.2,hs.2.2.1,hs.2.2.2,hv⟩)), Subtype.ext h.symm⟩

/-- Bijection onto the actual frozen quotient subtype. -/
noncomputable def zCheckEquiv (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : ZCheckForm C L ≃ ZSite C L :=
  Equiv.ofBijective (zCheckSite C L hodd)
    ⟨zCheckSite_injective C L hodd, zCheckSite_surjective C L hodd⟩

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

theorem xSite_card (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Fintype.card (XSite C L) = Fintype.card X +
      ((L - 1) / 2) * Fintype.card (XEdge C) +
      ((L - 1) / 2)^2 * Fintype.card F := by
  classical
  have hc (b : ℕ) (hb : b < 2) : Fintype.card (CountCoord L b) = (L - 1) / 2 :=
    (Fintype.card_congr (countCoordEquiv L b hodd hb)).trans (Fintype.card_fin _)
  rw [← Fintype.card_congr (xCheckEquiv C L hodd)]
  simp only [XCheckForm, Fintype.card_sum, Fintype.card_prod,
    hc 0 (by omega)]
  ring

@[simp] theorem xSite_card_one (C : TannerSquares X Q Z F) :
    Fintype.card (XSite C 1) = Fintype.card X := by
  simpa using xSite_card C 1 (by decide)

theorem zSite_card (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Fintype.card (ZSite C L) = Fintype.card Z +
      ((L - 1) / 2) * Fintype.card (ZEdge C) +
      ((L - 1) / 2)^2 * Fintype.card F := by
  classical
  have hc (b : ℕ) (hb : b < 2) : Fintype.card (CountCoord L b) = (L - 1) / 2 :=
    (Fintype.card_congr (countCoordEquiv L b hodd hb)).trans (Fintype.card_fin _)
  rw [← Fintype.card_congr (zCheckEquiv C L hodd)]
  simp only [ZCheckForm, Fintype.card_sum, Fintype.card_prod,
    hc 0 (by omega), hc 1 (by omega)]
  ring

@[simp] theorem zSite_card_one (C : TannerSquares X Q Z F) :
    Fintype.card (ZSite C 1) = Fintype.card Z := by
  simpa using zSite_card C 1 (by decide)

/-- Integer Euler count only; no assertion about ranks or homology. -/
theorem subdivision_euler_identity (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) :
    (Fintype.card (QSite C L) : ℤ) - Fintype.card (XSite C L) -
      Fintype.card (ZSite C L) =
    (Fintype.card Q : ℤ) - Fintype.card X - Fintype.card Z := by
  have hsplit : L - 1 = 2 * ((L - 1) / 2) := by omega
  have hsquare : (L - 1)^2 / 2 = 2 * ((L - 1) / 2)^2 := by
    conv_lhs => rw [hsplit]
    have he : (2 * ((L - 1) / 2))^2 = (2 * ((L - 1) / 2)^2) * 2 := by ring
    rw [he, Nat.mul_div_left _ (by omega : 0 < 2)]
  rw [qSite_card C L hodd, xSite_card C L hodd, zSite_card C L hodd, hsquare]
  push_cast
  ring

end Finite
end FractionalDimension.Subdivision
