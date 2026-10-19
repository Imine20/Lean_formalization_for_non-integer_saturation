import FractionalDimension.SubdivisionNormalForms

/-! Exact counting of the physical quotient. With the frozen coloring, data
interiors have opposite coordinate parity; equal parity describes checks. -/
namespace FractionalDimension.Subdivision

variable {X Q Z F : Type*}

/-- Strict edge coordinates of a specified parity. -/
def CountCoord (L b : ℕ) :=
  {t : Fin (L + 1) // 0 < (t : ℕ) ∧ (t : ℕ) < L ∧ (t : ℕ) % 2 = b}

noncomputable instance countCoordFintype (L b : ℕ) : Fintype (CountCoord L b) := by
  classical
  unfold CountCoord
  infer_instance

/-- The two opposite-parity classes of strict data interiors. -/
abbrev CountInterior (L : ℕ) :=
  (CountCoord L 0 × CountCoord L 1) ⊕ (CountCoord L 1 × CountCoord L 0)

/-- Canonical labels retain original incidence IDs and independent face IDs. -/
abbrev QCountForm (C : TannerSquares X Q Z F) (L : ℕ) :=
  Q ⊕ (XEdge C × CountCoord L 1) ⊕ (ZEdge C × CountCoord L 1) ⊕
    (F × CountInterior L)

noncomputable def countInteriorGrid {L : ℕ} : CountInterior L → Grid L
  | .inl p => (p.1.val, p.2.val)
  | .inr p => (p.1.val, p.2.val)

theorem countInteriorGrid_strict {L : ℕ} (p : CountInterior L) :
    StrictInterior (countInteriorGrid p) := by
  rcases p with ⟨u,v⟩ | ⟨u,v⟩ <;>
    exact ⟨u.property.1, u.property.2.1, v.property.1, v.property.2.1⟩

theorem countInteriorGrid_level {L : ℕ} (p : CountInterior L) :
    gridLevel (countInteriorGrid p).1 (countInteriorGrid p).2 = 1 := by
  rcases p with ⟨u,v⟩ | ⟨u,v⟩ <;>
    simp [countInteriorGrid, gridLevel, u.property.2.2, v.property.2.2]

theorem countInteriorGrid_injective {L : ℕ} :
    Function.Injective (@countInteriorGrid L) := by
  intro a b h
  rcases a with ⟨u,v⟩ | ⟨u,v⟩ <;> rcases b with ⟨s,t⟩ | ⟨s,t⟩
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  · have he := congrArg (fun p : Grid L => (p.1 : ℕ) % 2) h
    simp [countInteriorGrid, u.property.2.2, s.property.2.2] at he
  · have he := congrArg (fun p : Grid L => (p.1 : ℕ) % 2) h
    simp [countInteriorGrid, u.property.2.2, s.property.2.2] at he
  · exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))

noncomputable def qCountRaw (C : TannerSquares X Q Z F) (L : ℕ) :
    QCountForm C L → RawVertex C L
  | .inl q => .oldQ q
  | .inr (.inl (e,t)) => .xEdge e t.val
  | .inr (.inr (.inl (e,t))) => .zEdge e t.val
  | .inr (.inr (.inr (f,p))) => .face f (countInteriorGrid p)

noncomputable def qCountSite (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (a : QCountForm C L) : QSite C L := by
  refine ⟨site C L (qCountRaw C L a), ?_⟩
  rcases a with q | ⟨e,t⟩ | ⟨e,t⟩ | ⟨f,p⟩
  · rfl
  · simp [qCountRaw, level_site, rawKey, keyLevel, ne_of_gt t.property.1,
      ne_of_lt t.property.2.1, t.property.2.2]
  · simp [qCountRaw, level_site, rawKey, keyLevel, ne_of_gt t.property.1,
      ne_of_lt t.property.2.1, t.property.2.2]
  · exact (level_face_site C L hodd f _).trans (countInteriorGrid_level p)

theorem rawKey_xCount (C : TannerSquares X Q Z F) (L b : ℕ)
    (e : XEdge C) (t : CountCoord L b) :
    rawKey C L (.xEdge e t.val) = .xEdge e.val.1 e.val.2 t.val := by
  simp [rawKey, ne_of_gt t.property.1, ne_of_lt t.property.2.1]

theorem rawKey_zCount (C : TannerSquares X Q Z F) (L b : ℕ)
    (e : ZEdge C) (t : CountCoord L b) :
    rawKey C L (.zEdge e t.val) = .zEdge e.val.1 e.val.2 t.val := by
  simp [rawKey, ne_of_gt t.property.1, ne_of_lt t.property.2.1]

theorem rawKey_interiorCount (C : TannerSquares X Q Z F) (L : ℕ)
    (f : F) (p : CountInterior L) :
    rawKey C L (.face f (countInteriorGrid p)) =
      .interior f (countInteriorGrid p).1 (countInteriorGrid p).2 := by
  exact strict_interior_key C L f _ _ (countInteriorGrid_strict p).1
    (countInteriorGrid_strict p).2.2.1 (countInteriorGrid_strict p).2.1
    (countInteriorGrid_strict p).2.2.2

theorem qCountSite_injective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : Function.Injective (qCountSite C L hodd) := by
  intro a b h
  have hk := congrArg (fun w : QSite C L => siteKey C L w.val) h
  change rawKey C L (qCountRaw C L a) = rawKey C L (qCountRaw C L b) at hk
  rcases a with q | ⟨e,t⟩ | ⟨e,t⟩ | ⟨f,p⟩ <;>
    rcases b with r | ⟨d,s⟩ | ⟨d,s⟩ | ⟨g,v⟩
  all_goals
    simp only [qCountRaw, rawKey_xCount, rawKey_zCount, rawKey_interiorCount] at hk
    try { contradiction }
  · exact congrArg Sum.inl (VertexKey.oldQ.inj hk)
  · obtain ⟨h1,h2,h3⟩ := VertexKey.xEdge.inj hk
    have he : e = d := Subtype.ext (Prod.ext h1 h2)
    have ht : t = s := Subtype.ext (Fin.ext h3)
    subst d; subst s; rfl
  · obtain ⟨h1,h2,h3⟩ := VertexKey.zEdge.inj hk
    have he : e = d := Subtype.ext (Prod.ext h1 h2)
    have ht : t = s := Subtype.ext (Fin.ext h3)
    subst d; subst s; rfl
  · obtain ⟨h1,h2,h3⟩ := VertexKey.interior.inj hk
    have hp : p = v := countInteriorGrid_injective (Prod.ext (Fin.ext h2) (Fin.ext h3))
    subst g; subst v; rfl

theorem qCountSite_surjective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : Function.Surjective (qCountSite C L hodd) := by
  rintro ⟨w,hw⟩
  have hL : 0 < L := by omega
  cases site_normalForm C L hL w with
  | oldX x => simp [level_site, rawKey, keyLevel] at hw
  | oldQ q => exact ⟨.inl q, rfl⟩
  | oldZ z => simp [level_site, rawKey, keyLevel] at hw
  | xEdge e t ht0 htL =>
    have ht : (t : ℕ) % 2 = 1 := by
      simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hw
      split_ifs at hw
      all_goals omega
    exact ⟨.inr (.inl (e, ⟨t, ht0, htL, ht⟩)), rfl⟩
  | zEdge e t ht0 htL =>
    have ht : (t : ℕ) % 2 = 1 := by
      simp only [level_site, rawKey, ne_of_gt ht0, ne_of_lt htL, ↓reduceIte, keyLevel] at hw
      split_ifs at hw
      all_goals omega
    exact ⟨.inr (.inr (.inl (e, ⟨t, ht0, htL, ht⟩))), rfl⟩
  | interior f p hp =>
    have hg : gridLevel p.1 p.2 = 1 := (level_face_site C L hodd f p).symm.trans hw
    have hpar : ((p.1 : ℕ) % 2 = 0 ∧ (p.2 : ℕ) % 2 = 1) ∨
        ((p.1 : ℕ) % 2 = 1 ∧ (p.2 : ℕ) % 2 = 0) := by
      unfold gridLevel at hg
      split_ifs at hg <;> omega
    rcases hpar with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨.inr (.inr (.inr (f, .inl
        (⟨p.1, hp.1, hp.2.1, hu⟩, ⟨p.2, hp.2.2.1, hp.2.2.2, hv⟩)))), rfl⟩
    · exact ⟨.inr (.inr (.inr (f, .inr
        (⟨p.1, hp.1, hp.2.1, hu⟩, ⟨p.2, hp.2.2.1, hp.2.2.2, hv⟩)))), rfl⟩

/-- An actual bijection with the physical quotient subtype, rather than a
face-multiplicity count. -/
noncomputable def qCountEquiv (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) : QCountForm C L ≃ QSite C L :=
  Equiv.ofBijective (qCountSite C L hodd)
    ⟨qCountSite_injective C L hodd, qCountSite_surjective C L hodd⟩

/-- Each strict parity class has (L-1)/2 members, also when L=1. -/
noncomputable def countCoordEquiv (L b : ℕ) (hodd : L % 2 = 1) (hb : b < 2) :
    CountCoord L b ≃ Fin ((L - 1) / 2) := by
  let toFin : CountCoord L b → Fin ((L - 1) / 2) := fun t =>
    ⟨((t.val : ℕ) - 1) / 2, by
      have ht := t.property
      omega⟩
  apply Equiv.ofBijective toFin
  constructor
  · intro t s h
    have he := congrArg Fin.val h
    dsimp [toFin] at he
    apply Subtype.ext
    apply Fin.ext
    have ht := t.property
    have hs := s.property
    omega
  · intro i
    let n := 2 * (i : ℕ) + if b = 0 then 2 else 1
    have hn : 0 < n ∧ n < L ∧ n % 2 = b := by
      have hi := i.isLt
      dsimp [n]
      split_ifs <;> omega
    refine ⟨⟨⟨n, by omega⟩, hn⟩, ?_⟩
    apply Fin.ext
    dsimp [toFin, n]
    split_ifs <;> omega

/-- Equal-parity strict grid labels. They become physical qubits after
reflection of the second coordinate, not under the identity grid embedding. -/
def CountEqualInterior (L : ℕ) :=
  {p : Grid L // StrictInterior p ∧ (p.1 : ℕ) % 2 = (p.2 : ℕ) % 2}

noncomputable instance countEqualInteriorFintype (L : ℕ) :
    Fintype (CountEqualInterior L) := by
  classical
  unfold CountEqualInterior
  infer_instance

noncomputable def countReflect {L : ℕ} (p : Grid L) : Grid L := (p.1, Fin.rev p.2)

@[simp] theorem countReflect_involutive {L : ℕ} (p : Grid L) :
    countReflect (countReflect p) = p := by simp [countReflect]

/-- Reflection realizes the requested equal-parity indexing while preserving
exactly the frozen physical coloring. -/
noncomputable def countInteriorReflectionEquiv (L : ℕ) (hodd : L % 2 = 1) :
    CountInterior L ≃ CountEqualInterior L := by
  let toEqual : CountInterior L → CountEqualInterior L := fun p =>
    ⟨countReflect (countInteriorGrid p), by
      rcases p with ⟨u,v⟩ | ⟨u,v⟩ <;>
        have hu := u.property <;> have hv := v.property <;>
        simp only [countReflect, countInteriorGrid, StrictInterior, Fin.val_rev] <;>
        omega⟩
  apply Equiv.ofBijective toEqual
  constructor
  · intro p q h
    have he := congrArg (fun t : CountEqualInterior L => countReflect t.val) h
    dsimp [toEqual] at he
    rw [countReflect_involutive, countReflect_involutive] at he
    exact countInteriorGrid_injective he
  · intro p
    let r := countReflect p.val
    have hr : StrictInterior r := by
      have hp := p.property.1
      dsimp [r, countReflect, StrictInterior] at *
      omega
    have hpar : ((r.1 : ℕ) % 2 = 0 ∧ (r.2 : ℕ) % 2 = 1) ∨
        ((r.1 : ℕ) % 2 = 1 ∧ (r.2 : ℕ) % 2 = 0) := by
      have hp := p.property
      dsimp [r, countReflect]
      unfold StrictInterior at hp
      omega
    have hex : ∃ q : CountInterior L, countInteriorGrid q = r := by
      rcases hpar with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact ⟨.inl (⟨r.1, hr.1, hr.2.1, hu⟩,
          ⟨r.2, hr.2.2.1, hr.2.2.2, hv⟩), rfl⟩
      · exact ⟨.inr (⟨r.1, hr.1, hr.2.1, hu⟩,
          ⟨r.2, hr.2.2.1, hr.2.2.2, hv⟩), rfl⟩
    obtain ⟨q,hq⟩ := hex
    refine ⟨q, Subtype.ext ?_⟩
    change countReflect (countInteriorGrid q) = p.val
    rw [hq]
    exact countReflect_involutive p.val

/-- A genuine quotient equivalence with equal-parity strict interior labels.
Its face component uses the explicit second-coordinate reflection above. -/
noncomputable def qCountEqualParityEquiv (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) :
    (Q ⊕ (XEdge C × CountCoord L 1) ⊕ (ZEdge C × CountCoord L 1) ⊕
      (F × CountEqualInterior L)) ≃ QSite C L :=
  (Equiv.sumCongr (Equiv.refl Q)
    (Equiv.sumCongr (Equiv.refl (XEdge C × CountCoord L 1))
      (Equiv.sumCongr (Equiv.refl (ZEdge C × CountCoord L 1))
        (Equiv.prodCongr (Equiv.refl F) (countInteriorReflectionEquiv L hodd).symm)))).trans
    (qCountEquiv C L hodd)

/-- At size one neither parity has a strict edge coordinate. -/
@[simp] theorem countCoord_card_one (b : ℕ) (hb : b < 2) :
    Fintype.card (CountCoord 1 b) = 0 := by
  simpa using Fintype.card_congr (countCoordEquiv 1 b (by decide) hb)

/-- At size one there are no strict data interiors. -/
@[simp] theorem countInterior_card_one : Fintype.card (CountInterior 1) = 0 := by
  simp only [CountInterior, Fintype.card_sum, Fintype.card_prod,
    countCoord_card_one 0 (by decide), countCoord_card_one 1 (by decide)]

/-- Every original incidence edge occurs on at least one named face.
This is an additional coverage condition, not a field of TannerSquares. -/
def FaceEdgeCovered (C : TannerSquares X Q Z F) : Prop :=
  (∀ e : XEdge C, ∃ f : F,
    e.val = (C.x f, C.q0 f) ∨ e.val = (C.x f, C.q1 f)) ∧
  (∀ e : ZEdge C, ∃ f : F,
    e.val = (C.z f, C.q0 f) ∨ e.val = (C.z f, C.q1 f))

section FiniteCount
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Exact physical qubit cardinality for every odd size, including size one.
No degree, face multiplicity, or orthogonality hypothesis is used. -/
theorem qSite_card (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Fintype.card (QSite C L) = Fintype.card Q +
      ((L - 1) / 2) * (Fintype.card (XEdge C) + Fintype.card (ZEdge C)) +
      ((L - 1)^2 / 2) * Fintype.card F := by
  classical
  have hc0 : Fintype.card (CountCoord L 0) = (L - 1) / 2 := by
    exact (Fintype.card_congr (countCoordEquiv L 0 hodd (by omega))).trans (Fintype.card_fin _)
  have hc1 : Fintype.card (CountCoord L 1) = (L - 1) / 2 := by
    exact (Fintype.card_congr (countCoordEquiv L 1 hodd (by omega))).trans (Fintype.card_fin _)
  have hsplit : L - 1 = 2 * ((L - 1) / 2) := by omega
  have hsquare : (L - 1)^2 / 2 = 2 * ((L - 1) / 2) * ((L - 1) / 2) := by
    conv_lhs => rw [hsplit]
    have he : (2 * ((L - 1) / 2)) ^ 2 =
        (2 * ((L - 1) / 2) * ((L - 1) / 2)) * 2 := by ring
    rw [he, Nat.mul_div_left _ (by omega : 0 < 2)]
  rw [← Fintype.card_congr (qCountEquiv C L hodd)]
  simp only [QCountForm, CountInterior, Fintype.card_sum, Fintype.card_prod, hc0, hc1]
  rw [hsquare]
  ring

@[simp] theorem qSite_card_one (C : TannerSquares X Q Z F) :
    Fintype.card (QSite C 1) = Fintype.card Q := by
  simpa using qSite_card C 1 (by decide)

/-- The exact count always contains the old qubits and all strict data interiors. -/
theorem qSite_card_lower (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1) :
    Fintype.card Q + ((L - 1)^2 / 2) * Fintype.card F ≤ Fintype.card (QSite C L) := by
  rw [qSite_card C L hodd]
  omega


/-- Face coverage bounds the number of original edges, with no restriction on
how many faces can share one edge. -/
theorem covered_edge_card (C : TannerSquares X Q Z F) (hcover : FaceEdgeCovered C) :
    Fintype.card (XEdge C) + Fintype.card (ZEdge C) ≤ 4 * Fintype.card F := by
  classical
  let fx : F ⊕ F → XEdge C := fun a => match a with
    | .inl f => ⟨(C.x f, C.q0 f), C.xq0 f⟩
    | .inr f => ⟨(C.x f, C.q1 f), C.xq1 f⟩
  let fz : F ⊕ F → ZEdge C := fun a => match a with
    | .inl f => ⟨(C.z f, C.q0 f), C.zq0 f⟩
    | .inr f => ⟨(C.z f, C.q1 f), C.zq1 f⟩
  have hx : Function.Surjective fx := by
    intro e
    obtain ⟨f, h | h⟩ := hcover.1 e
    · exact ⟨.inl f, Subtype.ext h.symm⟩
    · exact ⟨.inr f, Subtype.ext h.symm⟩
  have hz : Function.Surjective fz := by
    intro e
    obtain ⟨f, h | h⟩ := hcover.2 e
    · exact ⟨.inl f, Subtype.ext h.symm⟩
    · exact ⟨.inr f, Subtype.ext h.symm⟩
  have hxcard := Fintype.card_le_of_surjective fx hx
  have hzcard := Fintype.card_le_of_surjective fz hz
  simp only [Fintype.card_sum] at hxcard hzcard
  omega

/-- A uniform upper bound under explicit face-edge coverage. -/
theorem qSite_card_upper_covered (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hcover : FaceEdgeCovered C) :
    Fintype.card (QSite C L) ≤ Fintype.card Q + 2 * (Fintype.card F * L^2) := by
  have he := covered_edge_card C hcover
  have hk : L = 2 * ((L - 1) / 2) + 1 := by omega
  have hkcoef : 4 * ((L - 1) / 2) ≤ L^2 := by nlinarith
  have hscoef : (L - 1)^2 / 2 ≤ L^2 := by
    have hsub : L - 1 ≤ L := Nat.sub_le _ _
    have hdiv := Nat.div_le_self ((L - 1)^2) 2
    nlinarith
  have hedges := Nat.mul_le_mul_left ((L - 1) / 2) he
  have hscaled := Nat.mul_le_mul_right (Fintype.card F) hkcoef
  have hinterior := Nat.mul_le_mul_right (Fintype.card F) hscoef
  rw [qSite_card C L hodd]
  nlinarith

/-- For odd L ≥ 3, a uniform lower bound independent of edge coverage.
Together with the covered upper bound this is the stated quadratic Theta scale.
The cutoff is necessary: at L=1 all face interiors disappear. -/
theorem qSite_card_lower_quadratic (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (hL : 3 ≤ L) :
    Fintype.card F * L^2 + Fintype.card Q ≤ 8 * Fintype.card (QSite C L) := by
  have hk : L = 2 * ((L - 1) / 2) + 1 := by omega
  have hsplit : L - 1 = 2 * ((L - 1) / 2) := by omega
  have hsquare : (L - 1)^2 / 2 = 2 * ((L - 1) / 2) * ((L - 1) / 2) := by
    conv_lhs => rw [hsplit]
    have he : (2 * ((L - 1) / 2)) ^ 2 =
        (2 * ((L - 1) / 2) * ((L - 1) / 2)) * 2 := by ring
    rw [he, Nat.mul_div_left _ (by omega : 0 < 2)]
  have hcoef : L^2 ≤ 8 * ((L - 1)^2 / 2) := by
    rw [hsquare]
    have : 1 ≤ (L - 1) / 2 := by omega
    nlinarith
  have hscaled := Nat.mul_le_mul_right (Fintype.card F) hcoef
  have hlower := qSite_card_lower C L hodd
  nlinarith

end FiniteCount
end FractionalDimension.Subdivision
