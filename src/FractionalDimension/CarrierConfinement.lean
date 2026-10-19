import FractionalDimension.CarrierPaths

/-!
# Coordinate-window confinement for the actual group-labeled carrier

A changed sheet digit must have a licensed wall in the bounded coordinate
window of an actual graph walk. Finite restriction then bounds all compatible
original sheet labels. No ball-growth or covering estimate is assumed.
-/

namespace FractionalDimension.CarrierGeometry

/-- Every vertex occurring along an actual walk stays in its coordinate box. -/
theorem support_coordinate_bound {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) :
    ∀ v ∈ p.support, CoordinateBound c v p.length := by
  induction p with
  | @nil u =>
    intro v hv
    have heq : v = u := by simpa using hv
    subst v
    simp [CoordinateBound]
  | @cons c d e h p ih =>
    intro v hv
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp [CoordinateBound]
    · have htail := ih v hv
      have hstep := adjacent_coordinate_bound h
      dsimp [CoordinateBound] at htail hstep ⊢
      omega

/-- Empty gate windows force the endpoint digit to remain exactly unchanged. -/
theorem walk_digit_eq_of_empty_window {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) (i : Fin js.length)
    (hx : ∀ t : ℕ, c.x.val ≤ t + p.length → t ≤ c.x.val + p.length + 1 → ¬ GateAt js i t)
    (hy : ∀ t : ℕ, c.y.val ≤ t + p.length → t ≤ c.y.val + p.length + 1 → ¬ GateAt js i t) :
    encode c.sheet i = encode d.sheet i := by
  apply walk_digit_eq_of_gate_free p i
  intro v hv
  have hbounds := support_coordinate_bound p v hv
  constructor
  · intro t htlo hthi
    apply hx t
    · dsimp [CoordinateBound] at hbounds
      omega
    · dsimp [CoordinateBound] at hbounds
      omega
  · intro t htlo hthi
    apply hy t
    · dsimp [CoordinateBound] at hbounds
      omega
    · dsimp [CoordinateBound] at hbounds
      omega

/-- Every changed digit has a genuine licensed wall within one axis window. -/
theorem changed_digit_has_near_gate {H : Type*} {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) (i : Fin js.length)
    (hne : encode c.sheet i ≠ encode d.sheet i) :
    (∃ t : ℕ, c.x.val ≤ t + p.length ∧ t ≤ c.x.val + p.length + 1 ∧ GateAt js i t) ∨
      (∃ t : ℕ, c.y.val ≤ t + p.length ∧ t ≤ c.y.val + p.length + 1 ∧ GateAt js i t) := by
  by_contra hnot
  push_neg at hnot
  exact hne (walk_digit_eq_of_empty_window p i hnot.1 hnot.2)

/-- Every coarse-order wall belongs to the actual cutoff suffix grid. -/
theorem coarse_gate_dvd_cutoff_grid {js : List ℕ} {i : Fin js.length} {k t : ℕ}
    (hik : i.val < k) (hgate : GateAt js i t) : suffixScale js k ∣ t :=
  (suffixScale_dvd (Nat.succ_le_iff.mpr hik)).trans hgate.1

noncomputable def allowedSheets {H : Type*} [Fintype H] {b : ℕ} {m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (A : Finset (Fin m)) : Finset H := by
  classical
  exact Finset.univ.filter (fun h => ∀ i : Fin m, i ∉ A → encode g i = encode h i)

/-- An arbitrary finite set of allowed digit changes gives exactly the expected
b^|A| upper bound on original sheet labels. -/
theorem allowedSheets_card_le {H : Type*} [Fintype H] {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (A : Finset (Fin m)) :
    (allowedSheets encode g A).card ≤ b ^ A.card := by
  classical
  let f (h : H) : A → Fin b := fun i => encode h i.val
  have hinj : (allowedSheets encode g A : Set H).InjOn f := by
    intro h hh k hk heq
    apply encode.injective
    funext i
    by_cases hi : i ∈ A
    · exact congrFun heq ⟨i, hi⟩
    · have hgh : ∀ i : Fin m, i ∉ A → encode g i = encode h i :=
        (Finset.mem_filter.mp hh).2
      have hgk : ∀ i : Fin m, i ∉ A → encode g i = encode k i :=
        (Finset.mem_filter.mp hk).2
      exact (hgh i hi).symm.trans (hgk i hi)
  have hcard : (allowedSheets encode g A).card ≤ Fintype.card (A → Fin b) := by
    simpa only [Finset.card_univ] using
      (Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hcard

noncomputable def nearGateOrders (js : List ℕ) (x y R : ℕ) : Finset (Fin js.length) := by
  classical
  exact Finset.univ.filter (fun i =>
    (∃ t : ℕ, x ≤ t + R ∧ t ≤ x + R + 1 ∧ GateAt js i t) ∨
      (∃ t : ℕ, y ≤ t + R ∧ t ≤ y + R + 1 ∧ GateAt js i t))

/-- The original group label at the endpoint of any walk belongs to the exact
finite class specified by the licensed-wall window. -/
theorem walk_endpoint_mem_allowedSheets {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) :
    d.sheet ∈ allowedSheets encode c.sheet (nearGateOrders js c.x.val c.y.val p.length) := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i hi
  by_contra hne
  apply hi
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, changed_digit_has_near_gate p i hne⟩

/-- Enlarging the actual coordinate window can only add licensed digit orders. -/
theorem nearGateOrders_mono (js : List ℕ) (x y r R : ℕ) (hr : r ≤ R) :
    nearGateOrders js x y r ⊆ nearGateOrders js x y R := by
  classical
  intro i hi
  have hnear := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hnear with ⟨t, hlow, hhigh, hgate⟩ | ⟨t, hlow, hhigh, hgate⟩
  · exact Or.inl ⟨t, by omega, by omega, hgate⟩
  · exact Or.inr ⟨t, by omega, by omega, hgate⟩

/-- Allowing more digit changes enlarges the class of original group sheets. -/
theorem allowedSheets_mono {H : Type*} [Fintype H] {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    allowedSheets encode g A ⊆ allowedSheets encode g B := by
  classical
  intro h hh
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i hi
  exact (Finset.mem_filter.mp hh).2 i (fun hiA => hi (hAB hiA))

/-- A walk of length at most R lands inside the radius-R allowed sheet class. -/
theorem short_walk_endpoint_mem_allowedSheets {H : Type*} [Fintype H] {b : ℕ} {js : List ℕ}
    {encode : H ≃ DigitWord b js.length} {c d : Cell H js.prod}
    (p : (cellGraph js encode).Walk c d) (R : ℕ) (hp : p.length ≤ R) :
    d.sheet ∈ allowedSheets encode c.sheet (nearGateOrders js c.x.val c.y.val R) :=
  allowedSheets_mono encode c.sheet
    (nearGateOrders_mono js c.x.val c.y.val p.length R hp)
    (walk_endpoint_mem_allowedSheets p)

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.support_coordinate_bound
#print axioms FractionalDimension.CarrierGeometry.changed_digit_has_near_gate
#print axioms FractionalDimension.CarrierGeometry.coarse_gate_dvd_cutoff_grid
#print axioms FractionalDimension.CarrierGeometry.allowedSheets_card_le
#print axioms FractionalDimension.CarrierGeometry.walk_endpoint_mem_allowedSheets

#print axioms FractionalDimension.CarrierGeometry.short_walk_endpoint_mem_allowedSheets
