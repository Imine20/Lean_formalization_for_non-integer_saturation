import CarrierUnitMesh.CoarseWalks
import CarrierUnitMesh.BallComparisons

/-! Source-only candidate: actual floor-map fibers in the licensed carrier.
No compilation or formal acceptance is claimed for this new leaf.
The bound uses the genuine compatible-sheet class and four coordinate parities.
The max(1,b) base includes the b=0, empty-subdivision boundary correctly. -/
namespace FractionalDimension.CarrierUnitMesh
open CarrierGeometry
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type*} {b : ℕ} {js : List ℕ}

/-- Restriction to the actual active gate orders bounds a sheet class even at b=0. -/
theorem compatibleSheets_card_le_max [Fintype H]
    (e : H ≃ DigitWord b js.length) (g : H) (X Y : ℕ) :
    (compatibleSheets js e g X Y).card ≤ (max 1 b)^2 := by
  classical
  let T := activeOrders js X Y
  let f (h : H) : T → Fin b := fun i => e h i.val
  have hinj : (compatibleSheets js e g X Y : Set H).InjOn f := by
    intro h hh k hk heq
    apply e.injective
    funext i
    by_cases hi : i ∈ T
    · exact congrFun heq ⟨i,hi⟩
    · have hnot : ¬ GateAt js i X ∧ ¬ GateAt js i Y := by
        simpa only [T,activeOrders,Finset.mem_filter,Finset.mem_univ,true_and,not_or] using hi
      have hgh : SheetCompatible js e g h X Y := (Finset.mem_filter.mp hh).2
      have hgk : SheetCompatible js e g k X Y := (Finset.mem_filter.mp hk).2
      exact (hgh i hnot.1 hnot.2).symm.trans (hgk i hnot.1 hnot.2)
  have hcard : (compatibleSheets js e g X Y).card ≤ Fintype.card (T → Fin b) := by
    simpa only [Finset.card_univ] using
      (Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj)
  calc
    _ ≤ Fintype.card (T → Fin b) := hcard
    _ = b^T.card := by simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    _ ≤ (max 1 b)^T.card := Nat.pow_le_pow_left (Nat.le_max_right 1 b) _
    _ ≤ (max 1 b)^2 := pow_le_pow_right' (Nat.le_max_left 1 b)
      (active_orders_card_le_two js X Y)

/-- Four parities suffice; the upper boundary is clamped to the real fine grid. -/
def parityFin {L : ℕ} (X : Fin (L+1)) (a : Fin 2) : Fin (2*L+1) :=
  ⟨min (2*X.val+a.val) (2*L),by
    have := Nat.min_le_right (2*X.val+a.val) (2*L)
    omega⟩

theorem parityFin_recovers {L : ℕ} (X : Fin (L+1)) (A : Fin (2*L+1))
    (hA : floorFin A=X) :
    parityFin X ⟨A.val%2,Nat.mod_lt _ (by decide)⟩=A := by
  apply Fin.ext
  have hx := congrArg Fin.val hA
  dsimp [floorFin] at hx
  have ha := A.isLt
  dsimp [parityFin]
  omega

/-- A literal finite set containing every fine preimage of a fixed coarse representative. -/
def coarseFloorGrid (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (js.prod+1)) : Finset (RefinedVertex js e) := by
  classical
  letI : Fintype H := encodedSheetFintype e
  exact ((compatibleSheets js e g X.val Y.val).product
    (Finset.univ : Finset (Fin 2 × Fin 2))).image
      (fun p => refinedMk e p.1 (parityFin X p.2.1) (parityFin Y p.2.2))

/-- Every actual floor preimage belongs to the explicit sheet/parity enumeration. -/
theorem mem_coarseFloorGrid_of_floor_eq (e : H ≃ DigitWord b js.length) (h : H)
    (X Y : Fin (js.prod+1)) (v : RefinedVertex js e)
    (hf : floorVertex e v=carrierVertexMk e h X Y) : v ∈ coarseFloorGrid e h X Y := by
  classical
  letI : Fintype H := encodedSheetFintype e
  revert hf
  refine Quotient.inductionOn v ?_
  rintro ⟨g,A,B⟩ hf
  have hf' : carrierVertexMk e g (floorFin A) (floorFin B)=carrierVertexMk e h X Y := by
    exact (floorVertex_mk e g A B).symm.trans hf
  obtain ⟨hA,hB,hs⟩ := (carrierVertexMk_eq_iff e g h (floorFin A) (floorFin B) X Y).mp hf'
  have hs' : SheetCompatible js e h g X.val Y.val := by
    apply sheetCompatible_symm
    simpa only [hA,hB] using hs
  let a : Fin 2 := ⟨A.val%2,Nat.mod_lt _ (by decide)⟩
  let c : Fin 2 := ⟨B.val%2,Nat.mod_lt _ (by decide)⟩
  have ha : parityFin X a=A := parityFin_recovers X A hA
  have hc : parityFin Y c=B := parityFin_recovers Y B hB
  change refinedMk e g A B ∈ ((compatibleSheets js e h X.val Y.val).product
    (Finset.univ : Finset (Fin 2 × Fin 2))).image
      (fun p => refinedMk e p.1 (parityFin X p.2.1) (parityFin Y p.2.2))
  apply Finset.mem_image.mpr
  refine ⟨(g,(a,c)),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
  · simpa only [compatibleSheets,Finset.mem_filter,Finset.mem_univ,true_and] using hs'
  · change refinedMk e g (parityFin X a) (parityFin Y c)=refinedMk e g A B
    rw [ha,hc]

theorem card_coarseFloorGrid_le_max (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (js.prod+1)) : (coarseFloorGrid e g X Y).card ≤ 4*(max 1 b)^2 := by
  classical
  letI : Fintype H := encodedSheetFintype e
  change (((compatibleSheets js e g X.val Y.val).product
    (Finset.univ : Finset (Fin 2 × Fin 2))).image
      (fun p => refinedMk e p.1 (parityFin X p.2.1) (parityFin Y p.2.2))).card ≤ _
  calc
    _ ≤ ((compatibleSheets js e g X.val Y.val).product
        (Finset.univ : Finset (Fin 2 × Fin 2))).card := Finset.card_image_le
    _ = 4*(compatibleSheets js e g X.val Y.val).card := by simp [Nat.mul_comm]
    _ ≤ 4*(max 1 b)^2 := Nat.mul_le_mul_left 4 (compatibleSheets_card_le_max e g X.val Y.val)

/-- The true entire floor fiber; finiteness is derived from the actual encoding. -/
def floorFiber (e : H ≃ DigitWord b js.length) (u : CarrierVertex js e) :
    Finset (RefinedVertex js e) := by
  classical
  letI : Fintype (RefinedVertex js e) := refinedVertexFintype e
  exact Finset.univ.filter (fun v => floorVertex e v=u)

@[simp] theorem mem_floorFiber (e : H ≃ DigitWord b js.length)
    (u : CarrierVertex js e) (v : RefinedVertex js e) :
    v ∈ floorFiber e u ↔ floorVertex e v=u := by
  classical
  simp only [floorFiber,Finset.mem_filter,Finset.mem_univ,true_and]

theorem floorFiber_subset_coarseFloorGrid (e : H ≃ DigitWord b js.length) (g : H)
    (X Y : Fin (js.prod+1)) :
    floorFiber e (carrierVertexMk e g X Y) ⊆ coarseFloorGrid e g X Y := by
  intro v hv
  exact mem_coarseFloorGrid_of_floor_eq e g X Y v ((mem_floorFiber e _ v).mp hv)

/-- Uniform cardinal bound from licensed sheet choices and actual coordinate parities. -/
theorem floorFiber_card_le_max (e : H ≃ DigitWord b js.length) (u : CarrierVertex js e) :
    (floorFiber e u).card ≤ 4*(max 1 b)^2 := by
  refine Quotient.inductionOn u ?_
  rintro ⟨g,X,Y⟩
  exact (Finset.card_le_card (floorFiber_subset_coarseFloorGrid e g X Y)).trans
    (card_coarseFloorGrid_le_max e g X Y)

/-- The b-squared specialization requires an explicit positive alphabet. -/
theorem floorFiber_card_le (hb : 1 ≤ b) (e : H ≃ DigitWord b js.length)
    (u : CarrierVertex js e) : (floorFiber e u).card ≤ 4*b^2 := by
  simpa only [Nat.max_eq_right hb] using floorFiber_card_le_max e u

theorem floorVertex_fiber_finite (e : H ≃ DigitWord b js.length) (u : CarrierVertex js e) :
    Set.Finite {v : RefinedVertex js e | floorVertex e v=u} := by
  apply (floorFiber e u).finite_toSet.subset
  intro v hv
  exact (mem_floorFiber e u v).mpr hv

theorem finset_floorVertex_fiber_card_le_max (e : H ≃ DigitWord b js.length)
    (u : CarrierVertex js e) (t : Finset (RefinedVertex js e))
    (ht : ∀ v ∈ t, floorVertex e v=u) : t.card ≤ 4*(max 1 b)^2 := by
  apply (Finset.card_le_card ?_).trans (floorFiber_card_le_max e u)
  intro v hv
  exact (mem_floorFiber e u v).mpr (ht v hv)

end
end FractionalDimension.CarrierUnitMesh