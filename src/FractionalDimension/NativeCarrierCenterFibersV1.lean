import FractionalDimension.PhysicalCheckRows

/-! SOURCE_NOT_COMPILED. Genuine carrier-vertex fibers, before counting actual check labels.
These bounds count raw quotient representatives, not distinct Pauli values.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPhysicalPlacement
noncomputable section

/-- The exact quotient projection on genuine carrier vertices. -/
def rawVertexClass {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (p : RawCarrierVertex H js.prod) :
    CarrierVertex js encode :=
  carrierVertexMk encode p.1 p.2.1 p.2.2

/-- At one actual coordinate, at most two licensed digit orders can vary. -/
theorem sheet_class_fiber_card_le {H : Type*} [Fintype H] {b : ℕ}
    (js : List ℕ) (encode : H ≃ DigitWord b js.length) (hb : 0 < b)
    (h : H) (X Y : Fin (js.prod + 1)) :
    (finiteFiber (fun g => carrierVertexMk encode g X Y)
      (carrierVertexMk encode h X Y)).card ≤ b ^ 2 := by
  classical
  have hsub : finiteFiber (fun g => carrierVertexMk encode g X Y)
      (carrierVertexMk encode h X Y) ⊆
      allowedSheets encode h (activeOrders js X.val Y.val) := by
    intro g hg
    have hc := (carrierVertexMk_eq_iff encode g h X Y X Y).mp
      ((mem_finiteFiber (fun k => carrierVertexMk encode k X Y)
        (carrierVertexMk encode h X Y) g).mp hg)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    have hx : ¬GateAt js i X.val := by
      intro hx
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx⟩)
    have hy : ¬GateAt js i Y.val := by
      intro hy
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hy⟩)
    exact (hc.2.2 i hx hy).symm
  have hcount := active_orders_card_le_two js X.val Y.val
  have hpow : b ^ (activeOrders js X.val Y.val).card ≤ b ^ 2 := by
    have hcases : (activeOrders js X.val Y.val).card = 0 ∨
        (activeOrders js X.val Y.val).card = 1 ∨
        (activeOrders js X.val Y.val).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp only [h0, pow_zero, pow_two]
      nlinarith
    · simp only [h1, pow_one, pow_two]
      nlinarith
    · rw [h2]
  exact (Finset.card_le_card hsub).trans
    ((allowedSheets_card_le encode h _).trans hpow)

/-- The complete raw-vertex fiber has the same bound: coordinates cannot change. -/
theorem raw_vertex_fiber_card_le {H : Type*} [Fintype H] {b : ℕ}
    (js : List ℕ) (encode : H ≃ DigitWord b js.length) (hb : 0 < b)
    (v : CarrierVertex js encode) :
    (finiteFiber (rawVertexClass encode) v).card ≤ b ^ 2 := by
  classical
  refine Quotient.inductionOn v ?_
  rintro ⟨h, X, Y⟩
  change (finiteFiber (rawVertexClass encode) (carrierVertexMk encode h X Y)).card ≤ b ^ 2
  let F := finiteFiber (rawVertexClass encode) (carrierVertexMk encode h X Y)
  let G := finiteFiber (fun g => carrierVertexMk encode g X Y) (carrierVertexMk encode h X Y)
  let lift : F → G := fun p => by
    have hc := (carrierVertexMk_eq_iff encode p.val.1 h p.val.2.1 p.val.2.2 X Y).mp
      ((mem_finiteFiber (rawVertexClass encode)
        (carrierVertexMk encode h X Y) p.val).mp p.property)
    have hcompat : SheetCompatible js encode p.val.1 h X.val Y.val := by
      simpa only [hc.1, hc.2.1] using hc.2.2
    exact ⟨p.val.1, (mem_finiteFiber
      (fun k => carrierVertexMk encode k X Y)
      (carrierVertexMk encode h X Y) p.val.1).mpr
      ((carrierVertexMk_eq_iff encode p.val.1 h X Y X Y).mpr ⟨rfl, rfl, hcompat⟩)⟩
  have hinj : Function.Injective lift := by
    intro p q he
    have hg : p.val.1 = q.val.1 := congrArg (fun r : G => r.val) he
    have hp := (carrierVertexMk_eq_iff encode p.val.1 h p.val.2.1 p.val.2.2 X Y).mp
      ((mem_finiteFiber (rawVertexClass encode)
        (carrierVertexMk encode h X Y) p.val).mp p.property)
    have hq := (carrierVertexMk_eq_iff encode q.val.1 h q.val.2.1 q.val.2.2 X Y).mp
      ((mem_finiteFiber (rawVertexClass encode)
        (carrierVertexMk encode h X Y) q.val).mp q.property)
    apply Subtype.ext
    exact Prod.ext hg (Prod.ext (hp.1.trans hq.1.symm) (hp.2.1.trans hq.2.1.symm))
  have hcard : F.card ≤ G.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift hinj
  exact hcard.trans (sheet_class_fiber_card_le js encode hb h X Y)

/-- On the original congruence tower, the only parameter is its genuine branching. -/
theorem integral_raw_vertex_fiber_card_le (S : SubdivisionData) (ell : ℕ)
    (v : CarrierVertex S.ratios (integralPrefixEncoding ell S.ratios.length)) :
    (finiteFiber (rawVertexClass (integralPrefixEncoding ell S.ratios.length)) v).card ≤
      CongruenceDigits.branching ell ^ 2 := by
  apply raw_vertex_fiber_card_le
  unfold CongruenceDigits.branching
  positivity

end
end FractionalDimension.NativeCarrierCenterFibersV1
