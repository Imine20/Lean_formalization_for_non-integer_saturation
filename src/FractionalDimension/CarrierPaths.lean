import FractionalDimension.CarrierGeometry
import FractionalDimension.BalancedScales
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual grid walks and licensed digit changes in the fractional carrier

The sheet updates below use the given labeling equivalence and return elements
of the original sheet type H. They do not equip digit words with componentwise
group addition. The balanced ratio list is the actual floor-increment recipe.
-/

namespace FractionalDimension.CarrierGeometry

noncomputable def balancedRatios (lo hi : ℕ) (theta : ℝ) (m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin m => BalancedScales.factor lo hi theta i.val)

noncomputable def balancedSubdivision (lo hi : ℕ) (theta : ℝ) (m : ℕ)
    (hlo : 3 ≤ lo) (hhi : 3 ≤ hi) (hoddlo : Odd lo) (hoddhi : Odd hi) : SubdivisionData where
  ratios := balancedRatios lo hi theta m
  three_le := by
    intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    unfold BalancedScales.factor
    split_ifs <;> assumption
  odd := by
    intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    unfold BalancedScales.factor
    split_ifs <;> assumption

/-- The carrier side length is exactly the root's proved balanced integer product. -/
theorem balancedRatios_prod (lo hi : ℕ) (theta : ℝ) (m : ℕ) :
    (balancedRatios lo hi theta m).prod = BalancedScales.scale lo hi theta m := by
  unfold balancedRatios
  rw [List.prod_ofFn]
  exact Fin.prod_univ_eq_prod_range (BalancedScales.factor lo hi theta) m

/-- Change one licensed sheet digit, retaining the original underlying sheet type. -/
noncomputable def changeDigit {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (i : Fin m) (a : Fin b) : H :=
  encode.symm (Function.update (encode g) i a)

@[simp] theorem encode_changeDigit {H : Type*} {b m : ℕ}
    (encode : H ≃ DigitWord b m) (g : H) (i j : Fin m) (a : Fin b) :
    encode (changeDigit encode g i a) j = if j = i then a else encode g j := by
  classical
  simp [changeDigit, Function.update_apply]

/-- A licensed corner realizes a one-digit change in at most one actual cell edge. -/
theorem exists_one_step_digit_change {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (i : Fin js.length) (a : Fin b) (X Y : ℕ)
    (hc : CornerOf c X Y) (hgate : GateAt js i X ∨ GateAt js i Y) :
    ∃ p : (cellGraph js encode).Walk c ⟨changeDigit encode c.sheet i a, c.x, c.y⟩,
      p.length ≤ 1 := by
  classical
  let d : Cell H js.prod := ⟨changeDigit encode c.sheet i a, c.x, c.y⟩
  by_cases heq : c = d
  · exact ⟨SimpleGraph.Walk.nil.copy rfl heq, by simp⟩
  · have hadj : (cellGraph js encode).Adj c d := by
      refine ⟨heq, X, Y, hc, hc, ?_⟩
      intro j hjX hjY
      have hji : j ≠ i := by
        intro hsame
        subst j
        rcases hgate with h | h
        · exact hjX h
        · exact hjY h
      change encode c.sheet j = encode (changeDigit encode c.sheet i a) j
      simp [hji]
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩

/-- A straight horizontal grid walk has exactly its integer coordinate length. -/
theorem exists_x_walk_forward {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (y : Fin js.prod) (a d : ℕ) :
    ∀ ha : a + d < js.prod,
      ∃ p : (cellGraph js encode).Walk
        ⟨g, ⟨a, by omega⟩, y⟩ ⟨g, ⟨a + d, ha⟩, y⟩, p.length = d := by
  induction d with
  | zero =>
    intro ha
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro ha
    have ha' : a + d < js.prod := by omega
    obtain ⟨p, hp⟩ := ih ha'
    have hstep : (cellGraph js encode).Adj
        (⟨g, ⟨a + d, ha'⟩, y⟩ : Cell H js.prod)
        (⟨g, ⟨a + (d + 1), ha⟩, y⟩ : Cell H js.prod) := by
      apply same_sheet_near_adjacent
      · intro heq
        have hx := congrArg (fun c : Cell H js.prod => c.x.val) heq
        dsimp at hx
        omega
      · rfl
      · dsimp [CoordinateBound]
        omega
    exact ⟨p.concat hstep, by simp [hp]⟩

/-- A straight vertical grid walk has exactly its integer coordinate length. -/
theorem exists_y_walk_forward {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (x : Fin js.prod) (a d : ℕ) :
    ∀ ha : a + d < js.prod,
      ∃ p : (cellGraph js encode).Walk
        ⟨g, x, ⟨a, by omega⟩⟩ ⟨g, x, ⟨a + d, ha⟩⟩, p.length = d := by
  induction d with
  | zero =>
    intro ha
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro ha
    have ha' : a + d < js.prod := by omega
    obtain ⟨p, hp⟩ := ih ha'
    have hstep : (cellGraph js encode).Adj
        (⟨g, x, ⟨a + d, ha'⟩⟩ : Cell H js.prod)
        (⟨g, x, ⟨a + (d + 1), ha⟩⟩ : Cell H js.prod) := by
      apply same_sheet_near_adjacent
      · intro heq
        have hy := congrArg (fun c : Cell H js.prod => c.y.val) heq
        dsimp at hy
        omega
      · rfl
      · dsimp [CoordinateBound]
        omega
    exact ⟨p.concat hstep, by simp [hp]⟩

def coordinateGap (a b : ℕ) : ℕ := a - b + (b - a)

theorem coordinateGap_comm (a b : ℕ) : coordinateGap a b = coordinateGap b a := by
  unfold coordinateGap
  omega

/-- Arbitrary horizontal travel is realized at its exact coordinate gap. -/
theorem exists_x_walk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (y x x' : Fin js.prod) :
    ∃ p : (cellGraph js encode).Walk ⟨g, x, y⟩ ⟨g, x', y⟩,
      p.length = coordinateGap x.val x'.val := by
  have hforward : ∀ u v : Fin js.prod, u.val ≤ v.val →
      ∃ p : (cellGraph js encode).Walk ⟨g, u, y⟩ ⟨g, v, y⟩,
        p.length = v.val - u.val := by
    intro u v huv
    obtain ⟨p, hp⟩ := exists_x_walk_forward encode g y u.val (v.val - u.val) (by omega)
    have hend : (⟨g, ⟨u.val + (v.val - u.val), by omega⟩, y⟩ : Cell H js.prod) = ⟨g, v, y⟩ := by
      apply Cell.ext
      · rfl
      · apply Fin.ext
        dsimp
        omega
      · rfl
    exact ⟨p.copy rfl hend, by simpa using hp⟩
  by_cases hle : x.val ≤ x'.val
  · obtain ⟨p, hp⟩ := hforward x x' hle
    refine ⟨p, ?_⟩
    rw [hp]
    unfold coordinateGap
    omega
  · obtain ⟨p, hp⟩ := hforward x' x (by omega)
    refine ⟨p.reverse, ?_⟩
    rw [SimpleGraph.Walk.length_reverse, hp]
    unfold coordinateGap
    omega

/-- Arbitrary vertical travel is realized at its exact coordinate gap. -/
theorem exists_y_walk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (g : H) (x y y' : Fin js.prod) :
    ∃ p : (cellGraph js encode).Walk ⟨g, x, y⟩ ⟨g, x, y'⟩,
      p.length = coordinateGap y.val y'.val := by
  have hforward : ∀ u v : Fin js.prod, u.val ≤ v.val →
      ∃ p : (cellGraph js encode).Walk ⟨g, x, u⟩ ⟨g, x, v⟩,
        p.length = v.val - u.val := by
    intro u v huv
    obtain ⟨p, hp⟩ := exists_y_walk_forward encode g x u.val (v.val - u.val) (by omega)
    have hend : (⟨g, x, ⟨u.val + (v.val - u.val), by omega⟩⟩ : Cell H js.prod) = ⟨g, x, v⟩ := by
      apply Cell.ext
      · rfl
      · rfl
      · apply Fin.ext
        dsimp
        omega
    exact ⟨p.copy rfl hend, by simpa using hp⟩
  by_cases hle : y.val ≤ y'.val
  · obtain ⟨p, hp⟩ := hforward y y' hle
    refine ⟨p, ?_⟩
    rw [hp]
    unfold coordinateGap
    omega
  · obtain ⟨p, hp⟩ := hforward y' y (by omega)
    refine ⟨p.reverse, ?_⟩
    rw [SimpleGraph.Walk.length_reverse, hp]
    unfold coordinateGap
    omega

/-- Every two coordinates on an original sheet are connected at Manhattan cost. -/
theorem exists_same_sheet_walk {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c d : Cell H js.prod)
    (hsheet : c.sheet = d.sheet) :
    ∃ p : (cellGraph js encode).Walk c d,
      p.length = coordinateGap c.x.val d.x.val + coordinateGap c.y.val d.y.val := by
  obtain ⟨p, hp⟩ := exists_x_walk encode c.sheet c.y c.x d.x
  obtain ⟨q, hq⟩ := exists_y_walk encode c.sheet d.x c.y d.y
  have hend : (⟨c.sheet, d.x, d.y⟩ : Cell H js.prod) = d := by
    apply Cell.ext
    · exact hsheet
    · rfl
    · rfl
  exact ⟨(p.append q).copy rfl hend, by simp [hp, hq]⟩

/-- Visit an actual vertical gate, change one digit, and return. The cost is
measured from the original cell and does not use an abstract graph edge. -/
theorem exists_digit_change_via_vertical_gate {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (c : Cell H js.prod)
    (i : Fin js.length) (a : Fin b) (t : ℕ) (ht : 0 < t) (htL : t < js.prod)
    (hgate : GateAt js i t) :
    ∃ p : (cellGraph js encode).Walk c ⟨changeDigit encode c.sheet i a, c.x, c.y⟩,
      p.length ≤ 2 * coordinateGap c.x.val (t - 1) + 1 := by
  let x : Fin js.prod := ⟨t - 1, by omega⟩
  obtain ⟨p, hp⟩ := exists_x_walk encode c.sheet c.y c.x x
  have hcorner : CornerOf (⟨c.sheet, x, c.y⟩ : Cell H js.prod) t c.y.val := by
    dsimp [CornerOf, x]
    omega
  obtain ⟨q, hq⟩ := exists_one_step_digit_change encode
    (⟨c.sheet, x, c.y⟩ : Cell H js.prod) i a t c.y.val hcorner (Or.inl hgate)
  obtain ⟨r, hr⟩ := exists_x_walk encode (changeDigit encode c.sheet i a) c.y x c.x
  refine ⟨p.append (q.append r), ?_⟩
  simp only [SimpleGraph.Walk.length_append, hp, hr]
  dsimp [x, coordinateGap] at *
  omega

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.balancedRatios_prod
#print axioms FractionalDimension.CarrierGeometry.exists_one_step_digit_change
#print axioms FractionalDimension.CarrierGeometry.exists_x_walk_forward
#print axioms FractionalDimension.CarrierGeometry.exists_y_walk_forward

#print axioms FractionalDimension.CarrierGeometry.exists_x_walk
#print axioms FractionalDimension.CarrierGeometry.exists_y_walk
#print axioms FractionalDimension.CarrierGeometry.exists_same_sheet_walk
#print axioms FractionalDimension.CarrierGeometry.exists_digit_change_via_vertical_gate
