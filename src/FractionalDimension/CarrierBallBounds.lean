import FractionalDimension.CarrierFineFibers

set_option backward.isDefEq.respectTransparency false

/-!
# Native balls in the original fractional carrier cell graph

The finite-ball estimates below count actual cells. Sheet labels remain the
original type H and are never equipped with a replacement digitwise group law.
-/

open scoped BigOperators

namespace FractionalDimension.CarrierGeometry

noncomputable def carrierBall {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod) (R : ℕ) :
    Finset (Cell H js.prod) := by
  classical
  exact Finset.univ.filter (fun d => (cellGraph js encode).dist c d ≤ R)

@[simp] theorem mem_carrierBall {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c d : Cell H js.prod) (R : ℕ) :
    d ∈ carrierBall encode c R ↔ (cellGraph js encode).dist c d ≤ R := by
  classical
  simp [carrierBall]

noncomputable def coordinateWindow {L : ℕ} (x : Fin L) (R : ℕ) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun y => coordinateGap x.val y.val ≤ R)

@[simp] theorem mem_coordinateWindow {L : ℕ} (x y : Fin L) (R : ℕ) :
    y ∈ coordinateWindow x R ↔ coordinateGap x.val y.val ≤ R := by
  classical
  simp [coordinateWindow]

theorem coordinateGap_le_iff (x y R : ℕ) :
    coordinateGap x y ≤ R ↔ x ≤ y + R ∧ y ≤ x + R := by
  unfold coordinateGap
  omega

/-- A one-dimensional actual coordinate window contains at most 2*R+1 cells. -/
theorem coordinateWindow_card_le {L : ℕ} (x : Fin L) (R : ℕ) :
    (coordinateWindow x R).card ≤ 2 * R + 1 := by
  classical
  let f : coordinateWindow x R → Fin (2 * R + 1) := fun y =>
    ⟨y.val.val + R - x.val, by
      have hy := (coordinateGap_le_iff x.val y.val.val R).mp
        ((mem_coordinateWindow x y.val R).mp y.property)
      omega⟩
  have hinj : Function.Injective f := by
    intro y z heq
    apply Subtype.ext
    apply Fin.ext
    have hy := (coordinateGap_le_iff x.val y.val.val R).mp
      ((mem_coordinateWindow x y.val R).mp y.property)
    have hz := (coordinateGap_le_iff x.val z.val.val R).mp
      ((mem_coordinateWindow x z.val R).mp z.property)
    have hv := congrArg Fin.val heq
    dsimp [f] at hv
    omega
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

/-- Every center, including a boundary center, has the expected truncated
one-dimensional window. -/
theorem coordinateWindow_card_lower {L : ℕ} (x : Fin L) (R : ℕ) :
    min L (R + 1) ≤ (coordinateWindow x R).card := by
  classical
  let w := min L (R + 1)
  let start := min x.val (L - w)
  have hwL : w ≤ L := min_le_left _ _
  have hwR : w ≤ R + 1 := min_le_right _ _
  have hroot := x.isLt
  have hxstart : x.val ≤ start + R := by
    dsimp [start, w]
    omega
  let f : Fin w → coordinateWindow x R := fun y =>
    ⟨⟨start + y.val, by
      have hy := y.isLt
      have hs : start ≤ L - w := min_le_right _ _
      omega⟩, by
      apply (mem_coordinateWindow x _ R).mpr
      apply (coordinateGap_le_iff _ _ _).mpr
      have hy := y.isLt
      have hs : start ≤ x.val := min_le_left _ _
      dsimp
      omega⟩
  have hinj : Function.Injective f := by
    intro y z h
    apply Fin.ext
    have hv := congrArg (fun u : coordinateWindow x R => u.val.val) h
    dsimp [f] at hv
    omega
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin, Fintype.card_coe] using hc

/-- A genuine ball is contained in the actual licensed sheet class times its
two coordinate windows. -/
theorem carrierBall_card_upper_windows {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (R : ℕ) :
    (carrierBall encode c R).card ≤
      (allowedSheets encode c.sheet (nearGateOrders S.ratios c.x.val c.y.val R)).card *
        (coordinateWindow c.x R).card * (coordinateWindow c.y R).card := by
  classical
  let A := allowedSheets encode c.sheet (nearGateOrders S.ratios c.x.val c.y.val R)
  let T := A ×ˢ (coordinateWindow c.x R ×ˢ coordinateWindow c.y R)
  let f : Cell H S.length → H × Fin S.length × Fin S.length :=
    fun d => (d.sheet, d.x, d.y)
  have hf : ∀ d ∈ carrierBall encode c R, f d ∈ T := by
    intro d hd
    have hdist := (mem_carrierBall encode c d R).mp hd
    obtain ⟨p, hp⟩ := (cellGraph_preconnected S encode c d).exists_walk_length_eq_dist
    have hlen : p.length ≤ R := hp ▸ hdist
    have hs := short_walk_endpoint_mem_allowedSheets p R hlen
    have hcoord := walk_coordinate_bound p
    rcases hcoord with ⟨hx1,hx2,hy1,hy2⟩
    have hx : d.x ∈ coordinateWindow c.x R := by
      apply (mem_coordinateWindow _ _ _).mpr
      apply (coordinateGap_le_iff _ _ _).mpr
      omega
    have hy : d.y ∈ coordinateWindow c.y R := by
      apply (mem_coordinateWindow _ _ _).mpr
      apply (coordinateGap_le_iff _ _ _).mpr
      omega
    exact Finset.mem_product.mpr ⟨hs, Finset.mem_product.mpr ⟨hx,hy⟩⟩
  have hinj : Function.Injective f := by
    intro d e h
    apply Cell.ext
    · exact congrArg (fun z => z.1) h
    · exact congrArg (fun z => z.2.1) h
    · exact congrArg (fun z => z.2.2) h
  have hc := Finset.card_le_card_of_injOn f hf hinj.injOn
  simpa only [T, Finset.card_product, mul_assoc] using hc

/-- This is the polynomial coordinate contribution to the upper ball count;
all remaining sheet variation is explicitly charged to licensed gate orders. -/
theorem carrierBall_card_upper {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (R : ℕ) :
    (carrierBall encode c R).card ≤
      b ^ (nearGateOrders S.ratios c.x.val c.y.val R).card * (2 * R + 1)^2 := by
  have hc := carrierBall_card_upper_windows S encode c R
  have hs := allowedSheets_card_le encode c.sheet (nearGateOrders S.ratios c.x.val c.y.val R)
  have hx := coordinateWindow_card_le c.x R
  have hy := coordinateWindow_card_le c.y R
  calc
    _ ≤ _ := hc
    _ ≤ (b ^ (nearGateOrders S.ratios c.x.val c.y.val R).card) *
        (2*R+1) * (2*R+1) := Nat.mul_le_mul (Nat.mul_le_mul hs hx) hy
    _ = _ := by ring

/-- Every rectangular set of fine-prefix sheets with the explicit routing
budget below is contained in an actual graph ball. -/
theorem carrierBall_card_lower_box {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (k R : ℕ) (X Y : Finset (Fin S.length))
    (hbudget : ∀ x ∈ X, ∀ y ∈ Y,
      3 * suffixScale S.ratios k + coordinateGap c.x.val x.val +
        coordinateGap c.y.val y.val ≤ R) :
    b ^ (S.ratios.length - k) * X.card * Y.card ≤ (carrierBall encode c R).card := by
  classical
  let T := prefixSheets encode c.sheet k ×ˢ (X ×ˢ Y)
  let f : H × Fin S.length × Fin S.length → Cell H S.length :=
    fun z => ⟨z.1,z.2.1,z.2.2⟩
  have hf : ∀ z ∈ T, f z ∈ carrierBall encode c R := by
    intro z hz
    rcases Finset.mem_product.mp hz with ⟨hs,hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx,hy⟩
    have hprefix := (Finset.mem_filter.mp hs).2
    obtain ⟨p,hp⟩ := exists_same_prefix_walk S encode c (f z) k hprefix
    apply (mem_carrierBall _ _ _ _).mpr
    apply (SimpleGraph.dist_le p).trans
    exact hp.trans (hbudget z.2.1 hx z.2.2 hy)
  have hinj : (T : Set (H × Fin S.length × Fin S.length)).InjOn f := by
    intro z hz w hw h
    apply Prod.ext
    · exact congrArg Cell.sheet h
    · apply Prod.ext
      · exact congrArg Cell.x h
      · exact congrArg Cell.y h
  have hc := Finset.card_le_card_of_injOn f hf hinj
  simpa only [T, Finset.card_product, prefixSheets_card, mul_assoc] using hc

/-- A radius budget 3*q_k+2*r gives an all-center lower ball bound, including
centers on the boundary of the square. -/
theorem carrierBall_card_lower {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (c : Cell H S.length) (k R r : ℕ)
    (hbudget : 3 * suffixScale S.ratios k + 2 * r ≤ R) :
    b ^ (S.ratios.length - k) * (min S.length (r+1))^2 ≤
      (carrierBall encode c R).card := by
  have hbox := carrierBall_card_lower_box S encode c k R
    (coordinateWindow c.x r) (coordinateWindow c.y r) (by
      intro x hx y hy
      have hx' := (mem_coordinateWindow _ _ _).mp hx
      have hy' := (mem_coordinateWindow _ _ _).mp hy
      omega)
  have hx := coordinateWindow_card_lower c.x r
  have hy := coordinateWindow_card_lower c.y r
  calc
    _ = b ^ (S.ratios.length - k) * min S.length (r+1) * min S.length (r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy
    _ ≤ _ := hbox

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.coordinateWindow_card_le
#print axioms FractionalDimension.CarrierGeometry.coordinateWindow_card_lower
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_upper_windows
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_upper
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_lower_box
#print axioms FractionalDimension.CarrierGeometry.carrierBall_card_lower