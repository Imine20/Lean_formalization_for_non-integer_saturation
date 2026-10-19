import FractionalDimension.CarrierGeometry
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact finite counting for the affine sphere argument

These theorems prove the counting step in manuscript lines 648--708. They do
not assume a sphere bound. Actual endpoints must supply their coarse pattern,
finite nonzero-slope affine candidates, coordinate window, and fine-fiber
multiplicity. Establishing those witnesses from the carrier normal form is a
separate geometric obligation, not hidden in the cardinality conclusion.
-/

open scoped BigOperators

namespace FractionalDimension.SphereCounting

attribute [local instance] Classical.propDecidable

/-- Integer affine axis lengths on one fixed candidate rectangle. -/
structure AxisAffines where
  xSlope : ℤ
  xOffset : ℤ
  ySlope : ℤ
  yOffset : ℤ

/-- Exactly the nonzero-slope property used by the sphere counting proof. -/
def AxisAffines.Nonzero (a : AxisAffines) : Prop :=
  a.xSlope ≠ 0 ∧ a.ySlope ≠ 0

/-- Coordinate pairs where at least one affine axis length equals the radius. -/
noncomputable def affineLevelSet (X Y : Finset ℤ) (a : AxisAffines) (r : ℤ) :
    Finset (ℤ × ℤ) := by
  classical
  exact (X.product Y).filter (fun p =>
    a.xSlope * p.1 + a.xOffset = r ∨ a.ySlope * p.2 + a.yOffset = r)

/-- A nonzero affine function has at most one solution in any finite window. -/
theorem affine_solutions_card_le_one (X : Finset ℤ) (slope offset r : ℤ)
    (hslope : slope ≠ 0) :
    (X.filter (fun x => slope * x + offset = r)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hmul : slope * x = slope * y := by linarith
  exact mul_left_cancel₀ hslope hmul

/-- A union of one vertical and one horizontal affine level has at most
`|X|+|Y|` points. This is a counting theorem, not a sphere-bound hypothesis. -/
theorem affine_level_card_le (X Y : Finset ℤ) (a : AxisAffines) (r : ℤ)
    (ha : a.Nonzero) :
    (affineLevelSet X Y a r).card ≤ X.card + Y.card := by
  classical
  let V := (X.filter (fun x => a.xSlope * x + a.xOffset = r)).product Y
  let H := X.product (Y.filter (fun y => a.ySlope * y + a.yOffset = r))
  have hV : V.card ≤ Y.card := by
    dsimp [V]
    rw [Finset.card_product]
    simpa using Nat.mul_le_mul_right Y.card
      (affine_solutions_card_le_one X a.xSlope a.xOffset r ha.1)
  have hH : H.card ≤ X.card := by
    dsimp [H]
    rw [Finset.card_product]
    simpa using Nat.mul_le_mul_left X.card
      (affine_solutions_card_le_one Y a.ySlope a.yOffset r ha.2)
  have heq : affineLevelSet X Y a r = V ∪ H := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [affineLevelSet, V, H, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_union]
    tauto
  calc
    (affineLevelSet X Y a r).card = (V ∪ H).card := congrArg Finset.card heq
    _ ≤ V.card + H.card := Finset.card_union_le V H
    _ ≤ Y.card + X.card := Nat.add_le_add hV hH
    _ = X.card + Y.card := Nat.add_comm _ _

/-- All affine candidates for one coarse endpoint pattern. -/
noncomputable def affineCover {ι : Type*} (X Y : Finset ℤ)
    (C : Finset ι) (a : ι → AxisAffines) (r : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact C.biUnion (fun i => affineLevelSet X Y (a i) r)

theorem affine_cover_card_le {ι : Type*} (X Y : Finset ℤ)
    (C : Finset ι) (a : ι → AxisAffines) (r : ℤ)
    (ha : ∀ i ∈ C, (a i).Nonzero) :
    (affineCover X Y C a r).card ≤ C.card * (X.card + Y.card) := by
  classical
  calc
    (affineCover X Y C a r).card ≤ ∑ i ∈ C, (affineLevelSet X Y (a i) r).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ C, (X.card + Y.card) := by
      apply Finset.sum_le_sum
      intro i hi
      exact affine_level_card_le X Y (a i) r (ha i hi)
    _ = C.card * (X.card + Y.card) := by simp

/-- The finite set of all coarse-pattern and coordinate candidates. -/
noncomputable def patternCover {P ι : Type*} (patterns : Finset P)
    (X Y : Finset ℤ) (C : P → Finset ι) (a : P → ι → AxisAffines)
    (r : ℤ) : Finset (P × (ℤ × ℤ)) := by
  classical
  exact patterns.biUnion (fun p => (affineCover X Y (C p) (a p) r).image (fun z => (p,z)))

theorem pattern_cover_card_le {P ι : Type*} (patterns : Finset P)
    (X Y : Finset ℤ) (C : P → Finset ι) (a : P → ι → AxisAffines)
    (r : ℤ) (K : ℕ) (hK : ∀ p ∈ patterns, (C p).card ≤ K)
    (ha : ∀ p ∈ patterns, ∀ i ∈ C p, (a p i).Nonzero) :
    (patternCover patterns X Y C a r).card ≤ patterns.card * K * (X.card + Y.card) := by
  classical
  calc
    (patternCover patterns X Y C a r).card ≤
        ∑ p ∈ patterns, ((affineCover X Y (C p) (a p) r).image (fun z => (p,z))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ p ∈ patterns, (affineCover X Y (C p) (a p) r).card := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.card_image_le
    _ ≤ ∑ p ∈ patterns, K * (X.card + Y.card) := by
      apply Finset.sum_le_sum
      intro p hp
      exact (affine_cover_card_le X Y (C p) (a p) r (ha p hp)).trans
        (Nat.mul_le_mul_right (X.card + Y.card) (hK p hp))
    _ = patterns.card * K * (X.card + Y.card) := by simp [Nat.mul_assoc]

/-- A standard finite fiber bound, proved by summing the actual fibers. -/
theorem card_le_target_card_mul {V T : Type*}
    (S : Finset V) (target : Finset T) (f : V → T) (F : ℕ)
    (hmaps : ∀ v ∈ S, f v ∈ target)
    (hfiber : ∀ t ∈ target, (S.filter (fun v => f v = t)).card ≤ F) :
    S.card ≤ target.card * F := by
  calc
    S.card = ∑ t ∈ target, (S.filter (fun v => f v = t)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _t ∈ target, F := by
      exact Finset.sum_le_sum hfiber
    _ = target.card * F := by simp

/-- Bounded coarse patterns, finite nonzero affine candidates, and genuine
fine-fiber multiplicities imply the complete endpoint cardinality bound.
No ball-growth or sphere-cardinality conclusion occurs in its hypotheses. -/
theorem finite_pattern_affine_fiber_bound {V P ι : Type*}

    (S : Finset V) (patterns : Finset P) (coarse : V → P)
    (coords : V → ℤ × ℤ) (X Y : Finset ℤ)
    (C : P → Finset ι) (a : P → ι → AxisAffines) (r : ℤ) (K F : ℕ)
    (hpattern : ∀ v ∈ S, coarse v ∈ patterns)
    (hcoords : ∀ v ∈ S, coords v ∈ X.product Y)
    (hlevel : ∀ v ∈ S, ∃ i ∈ C (coarse v),
      (a (coarse v) i).xSlope * (coords v).1 + (a (coarse v) i).xOffset = r ∨
      (a (coarse v) i).ySlope * (coords v).2 + (a (coarse v) i).yOffset = r)
    (hK : ∀ p ∈ patterns, (C p).card ≤ K)
    (ha : ∀ p ∈ patterns, ∀ i ∈ C p, (a p i).Nonzero)
    (hfiber : ∀ p z, (S.filter (fun v => coarse v = p ∧ coords v = z)).card ≤ F) :
    S.card ≤ patterns.card * K * (X.card + Y.card) * F := by
  classical
  let target := patternCover patterns X Y C a r
  let f : V → P × (ℤ × ℤ) := fun v => (coarse v, coords v)
  have hmaps : ∀ v ∈ S, f v ∈ target := by
    intro v hv
    obtain ⟨i, hi, haxis⟩ := hlevel v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨coarse v, hpattern v hv, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨coords v, ?_, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, ?_⟩
    exact Finset.mem_filter.mpr ⟨hcoords v hv, haxis⟩
  have hfiber' : ∀ t ∈ target, (S.filter (fun v => f v = t)).card ≤ F := by
    intro t _
    have heq : S.filter (fun v => f v = t) =
        S.filter (fun v => coarse v = t.1 ∧ coords v = t.2) := by
      ext v
      simp [f, Prod.ext_iff]
    rw [heq]
    exact hfiber t.1 t.2
  have hcard : S.card ≤ target.card * F := by
    calc
      S.card = ∑ t ∈ target, (S.filter (fun v => f v = t)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _t ∈ target, F := Finset.sum_le_sum hfiber'
      _ = target.card * F := by simp
  exact hcard.trans
    (Nat.mul_le_mul_right F (pattern_cover_card_le patterns X Y C a r K hK ha))

/-- The integer coordinate window of radius r contains exactly 2r+1 indices. -/
theorem centered_window_card (x : ℤ) (r : ℕ) :
    (Finset.Icc (x - (r : ℤ)) (x + (r : ℤ))).card = 2 * r + 1 := by
  rw [Int.card_Icc]
  have heq : x + (r : ℤ) + 1 - (x - (r : ℤ)) = ((2 * r + 1 : ℕ) : ℤ) := by omega
  rw [heq, Int.toNat_natCast]

/-- Two radius-r coordinate windows contribute at most 6r points to each
finite union of nonconstant affine axis level sets, for r at least one. -/
theorem centered_windows_card_sum_le (x y : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    (Finset.Icc (x - (r : ℤ)) (x + (r : ℤ))).card +
      (Finset.Icc (y - (r : ℤ)) (y + (r : ℤ))).card ≤ 6 * r := by
  rw [centered_window_card, centered_window_card]
  omega

end FractionalDimension.SphereCounting

#print axioms FractionalDimension.SphereCounting.affine_level_card_le
#print axioms FractionalDimension.SphereCounting.affine_cover_card_le
#print axioms FractionalDimension.SphereCounting.pattern_cover_card_le
#print axioms FractionalDimension.SphereCounting.finite_pattern_affine_fiber_bound
#print axioms FractionalDimension.SphereCounting.centered_windows_card_sum_le