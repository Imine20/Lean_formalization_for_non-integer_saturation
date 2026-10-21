import FractionalDimension.SphereNormalForm
import Mathlib.Combinatorics.SimpleGraph.Diam

set_option backward.isDefEq.respectTransparency false

/-!
The literal manuscript bound for the original licensed cell-intersection graph J.
A full horizontal sweep changes every necessary digit, with vertical motion
performed diagonally during that same sweep. Reflection chooses the short
approach-and-exit orientation. No unit graph or physical Star metric replaces J.
-/
namespace FractionalDimension.CarrierGeometry

private theorem exists_monotone_between_cells {H : Type*} {b : ℕ}
    (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (c d : Cell H S.length) (hx : c.x.val ≤ d.x.val) (hy : c.y.val ≤ d.y.val)
    (hs : d.y.val-c.y.val ≤ d.x.val-c.x.val)
    (hd : CrossedDigits e c.sheet d.sheet c.x.val (d.x.val-c.x.val)) :
    ∃ p : (cellGraph S.ratios e).Walk c d, p.length = d.x.val-c.x.val := by
  have hxend : c.x.val + (d.x.val-c.x.val) < S.ratios.prod := by
    change c.x.val + (d.x.val-c.x.val) < S.length
    simpa only [Nat.add_sub_of_le hx] using d.x.isLt
  have hyend : c.y.val + (d.y.val-c.y.val) < S.ratios.prod := by
    change c.y.val + (d.y.val-c.y.val) < S.length
    simpa only [Nat.add_sub_of_le hy] using d.y.isLt
  obtain ⟨p, hp⟩ := exists_monotone_licensed_walk e c.sheet d.sheet
    c.x.val c.y.val (d.x.val-c.x.val) (d.y.val-c.y.val) hxend hyend hs hd
  have result : ∃ p : (cellGraph S.ratios e).Walk c
      (⟨d.sheet, ⟨c.x.val+(d.x.val-c.x.val), hxend⟩,
        ⟨c.y.val+(d.y.val-c.y.val), hyend⟩⟩ : Cell H S.ratios.prod),
      p.length = d.x.val-c.x.val := by
    rcases c with ⟨g, ⟨x, hxlt⟩, ⟨y, hylt⟩⟩
    exact ⟨p, hp⟩
  have hxeq : c.x.val + (d.x.val-c.x.val) = d.x.val :=
    Nat.add_sub_of_le hx
  have hyeq : c.y.val + (d.y.val-c.y.val) = d.y.val :=
    Nat.add_sub_of_le hy
  have hend : (⟨d.sheet, ⟨c.x.val+(d.x.val-c.x.val), hxend⟩,
      ⟨c.y.val+(d.y.val-c.y.val), hyend⟩⟩ : Cell H S.ratios.prod) = d := by
    apply Cell.ext
    · rfl
    · exact Fin.ext hxeq
    · exact Fin.ext hyeq
  exact Eq.mp
    (congrArg (fun z : Cell H S.ratios.prod =>
      ∃ q : (cellGraph S.ratios e).Walk c z,
        q.length = d.x.val-c.x.val) hend) result

/-- One full horizontal sweep crosses a genuine internal gate of every order. -/
theorem crossedDigits_full_horizontal {H : Type*} {b : ℕ}
    (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length) (g h : H) :
    CrossedDigits e g h 0 (S.length-1) := by
  intro i _
  obtain ⟨t, ht, htL, hgate, _⟩ := nearest_gate_of_subdivision S i 0 S.length_pos
  exact ⟨t, ht, by omega, hgate⟩

private theorem ordered_distance_le_two_side {H : Type*} {b : ℕ}
    (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (c d : Cell H S.length) (hx : c.x.val ≤ d.x.val) (hy : c.y.val ≤ d.y.val) :
    (cellGraph S.ratios e).dist c d ≤ 2*S.length := by
  let a : Cell H S.length := ⟨c.sheet, ⟨0, S.length_pos⟩, c.y⟩
  let z : Cell H S.length := ⟨d.sheet, ⟨S.length-1, by have := S.length_pos; omega⟩, d.y⟩
  obtain ⟨pa, hpa⟩ := exists_monotone_between_cells S e a c
    (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
    (by intro i hi; exact (hi rfl).elim)
  obtain ⟨pm, hpm⟩ := exists_monotone_between_cells S e a z
    (by dsimp [a, z]; omega) (by simpa only [a, z] using hy)
    (by dsimp [a, z]; have := d.y.isLt; omega)
    (by simpa only [a, z, Nat.sub_zero] using crossedDigits_full_horizontal S e c.sheet d.sheet)
  obtain ⟨pz, hpz⟩ := exists_monotone_between_cells S e d z
    (by dsimp [z]; have := d.x.isLt; omega) (by dsimp [z]; omega)
    (by dsimp [z]; omega) (by intro i hi; exact (hi rfl).elim)
  have hdist := SimpleGraph.dist_le (pa.reverse.append (pm.append pz.reverse))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
    hpa, hpm, hpz] at hdist
  dsimp [a, z] at hdist
  have := c.x.isLt
  have := d.x.isLt
  omega

private theorem exists_ordered_reflection {L : ℕ} (x y : Fin L) :
    ∃ f : Bool, (flipCoordinate f x).val ≤ (flipCoordinate f y).val := by
  by_cases h : x.val ≤ y.val
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    have := x.isLt
    have := y.isLt
    dsimp [flipCoordinate]
    omega

/-- Literal J-distance bound, using the original graph and its proved reflections.
This includes empty sheet types and the empty-subdivision boundary. -/
theorem actual_distance_le_two_side {H : Type*} {b : ℕ}
    (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length)
    (c d : Cell H S.length) :
    (cellGraph S.ratios e).dist c d ≤ 2*S.length := by
  obtain ⟨fx, hx⟩ := exists_ordered_reflection c.x d.x
  obtain ⟨fy, hy⟩ := exists_ordered_reflection c.y d.y
  rw [← orient_distance S e fx fy c d]
  exact ordered_distance_le_two_side S e (orientCell fx fy c) (orientCell fx fy d) hx hy

/-- The manuscript's displayed diameter constant, without a nonemptiness or
finite-cardinality premise on H. A nonzero diameter itself supplies witnesses. -/
theorem actual_diameter_le_two_side {H : Type*} {b : ℕ}
    (S : SubdivisionData) (e : H ≃ DigitWord b S.ratios.length) :
    (cellGraph S.ratios e).diam ≤ 2*S.length := by
  by_cases hzero : (cellGraph S.ratios e).diam = 0
  · simp only [hzero, Nat.zero_le]
  · haveI : Nonempty (Cell H S.ratios.prod) := by
      rcases (cellGraph S.ratios e).nontrivial_of_diam_ne_zero hzero with ⟨⟨c, _, _⟩⟩
      exact ⟨c⟩
    obtain ⟨c, d, hcd⟩ := (cellGraph S.ratios e).exists_dist_eq_diam
    rw [← hcd]
    exact actual_distance_le_two_side S e c d

end FractionalDimension.CarrierGeometry
