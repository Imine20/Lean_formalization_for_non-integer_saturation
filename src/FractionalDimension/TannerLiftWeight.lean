import FractionalDimension.SubdivisionLiftWeight
import FractionalDimension.TannerFullSupport

/-!
# Genuine Tanner-seed incidence and physical lift-weight bounds

The two Boolean corner sectors are different named checks even when group
values or occurrence values repeat. The incidence upper bounds forget only a
forced group endpoint, so they are independent of the group cardinality.
These are exact middle-map bounds, not a claim about all physical logicals.
-/
namespace FractionalDimension.TannerSeed
open Subdivision LocalCodes
open scoped Classical

/-- Two genuinely distinct incident rows give incidence degree at least two. -/
theorem incidenceDegree_two_le {A B : Type*} [Fintype A]
    (H : A → B → F2) (b : B) (x y : A) (hxy : x ≠ y)
    (hx : H x b = 1) (hy : H y b = 1) : 2 ≤ incidenceDegree H b := by
  classical
  have hs : ({x, y} : Finset A) ⊆ Finset.univ.filter (fun a => H a b = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [hx, hy]
  have hc : ({x, y} : Finset A).card = 2 := by simp [hxy]
  calc
    2 = ({x, y} : Finset A).card := hc.symm
    _ ≤ incidenceDegree H b := Finset.card_le_card hs

/-- Incidences inject into Boolean sector and local row labels whenever their
original group endpoint is forced. No generator-value injectivity is used. -/
theorem incidenceDegree_le_local_rows {G A B Q : Type*}
    [Fintype G] [Fintype A] [Fintype B]
    (H : (Bool × G × A × B) → Q → F2) (q : Q) (endpoint : Bool → G)
    (hforced : ∀ x, H x q = 1 → x.2.1 = endpoint x.1) :
    incidenceDegree H q ≤ 2 * Fintype.card A * Fintype.card B := by
  classical
  have hcard : incidenceDegree H q = Fintype.card {x // H x q = 1} := by
    simp only [Fintype.card_subtype, incidenceDegree]
  rw [hcard]
  have hi : Function.Injective
      (fun x : {x : Bool × G × A × B // H x q = 1} => (x.val.1, x.val.2.2.1, x.val.2.2.2)) := by
    rintro ⟨⟨c, g, a, b⟩, hx⟩ ⟨⟨d, h, a', b'⟩, hy⟩ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    apply Subtype.ext
    have hg : g = h := (hforced _ hx).trans (hforced _ hy).symm
    exact Prod.ext rfl (Prod.ext hg rfl)
  simpa only [Fintype.card_prod, Fintype.card_bool, mul_assoc] using
    (Fintype.card_le_of_injective _ hi)

variable {G I J U V R Z : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype R] [Fintype Z]

omit [Fintype I] [Fintype J] [Fintype R] [Fintype Z] in
/-- Actual full-support local rows give two distinct X corner checks at every face. -/
theorem xEntry_degree_lower
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (f : Face G I J) :
    2 ≤ incidenceDegree (xEntry a b invI invJ u v) f := by
  obtain ⟨⟨ui0, vi0, h0⟩, ⟨ui1, vi1, h1⟩, _, _⟩ :=
    corner_rows_exist a b invI invJ u v r z hu hv hr hz f
  exact incidenceDegree_two_le _ f (false, f.1, ui0, vi0)
    (true, a f.2.1 * f.1 * b f.2.2, ui1, vi1) (by simp) h0 h1

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
/-- The two Z sectors remain distinct actual checks even for repeated group values. -/
theorem zEntry_degree_lower
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z) (f : Face G I J) :
    2 ≤ incidenceDegree (zEntry a b invI invJ r z) f := by
  obtain ⟨_, _, ⟨ri0, zi0, h0⟩, ⟨ri1, zi1, h1⟩⟩ :=
    corner_rows_exist a b invI invJ u v r z hu hv hr hz f
  exact incidenceDegree_two_le _ f (false, a f.2.1 * f.1, ri0, zi0)
    (true, f.1 * b f.2.2, ri1, zi1) (by simp) h0 h1

omit [Fintype I] [Fintype J] in
/-- Uniform X incidence bound independent of the original group size. -/
theorem xEntry_degree_upper
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (f : Face G I J) :
    incidenceDegree (xEntry a b invI invJ u v) f ≤
      2 * Fintype.card U * Fintype.card V := by
  apply incidenceDegree_le_local_rows _ f
    (fun c => if c then a f.2.1 * f.1 * b f.2.2 else f.1)
  rintro ⟨c, g, ui, vi⟩ hx
  cases c
  · simp only [xEntry, Bool.false_eq_true, ↓reduceIte, x00] at hx ⊢
    split_ifs at hx with hg
    · exact hg
    · exact (zero_ne_one hx).elim
  · simp only [xEntry, ↓reduceIte, x11] at hx ⊢
    split_ifs at hx with hg
    · exact hg
    · exact (zero_ne_one hx).elim

omit [Fintype I] [Fintype J] in
/-- Uniform Z incidence bound independent of the original group size. -/
theorem zEntry_degree_upper
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (r : R → I → F2) (z : Z → J → F2) (f : Face G I J) :
    incidenceDegree (zEntry a b invI invJ r z) f ≤
      2 * Fintype.card R * Fintype.card Z := by
  apply incidenceDegree_le_local_rows _ f
    (fun c => if c then f.1 * b f.2.2 else a f.2.1 * f.1)
  rintro ⟨c, g, ri, zi⟩ hx
  cases c
  · simp only [zEntry, Bool.false_eq_true, ↓reduceIte, z10] at hx ⊢
    split_ifs at hx with hg
    · exact hg
    · exact (zero_ne_one hx).elim
  · simp only [zEntry, ↓reduceIte, z01] at hx ⊢
    split_ifs at hx with hg
    · exact hg
    · exact (zero_ne_one hx).elim



section ExactSubdivision
variable [DecidableEq I] [DecidableEq J]
variable (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : Z → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)

/-- Actual exact sorted-edgewise subdivision amplifies every lifted X word by
L, with the opposite-degree condition discharged by proved corner support. -/
theorem exact_liftX_weight_lower
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (L : ℕ) (hodd : L % 2 = 1) (w : Face G I J → F2) :
    L * binaryWordWeight w ≤ binaryWordWeight
      (liftX (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) L w) := by
  apply liftX_weight_lower _ L hodd w
  intro q _
  exact zEntry_degree_lower a b invI invJ u v r z hu hv hr hz q

/-- The dual actual exact-subdivision amplification. -/
theorem exact_liftZ_weight_lower
    (hu : RowsFullSupport u) (hv : RowsFullSupport v)
    (hr : RowsFullSupport r) (hz : RowsFullSupport z)
    (L : ℕ) (hodd : L % 2 = 1) (w : Face G I J → F2) :
    L * binaryWordWeight w ≤ binaryWordWeight
      (liftZ (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) L w) := by
  apply liftZ_weight_lower _ L hodd w
  intro q _
  exact xEntry_degree_lower a b invI invJ u v r z hu hv hr hz q

/-- Actual lift upper coefficient depends only on the fixed local dual rows. -/
theorem exact_liftX_weight_upper
    (L : ℕ) (hodd : L % 2 = 1) (w : Face G I J → F2) :
    binaryWordWeight
      (liftX (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) L w) ≤
      (1 + ((L - 1) / 2) * (2 * Fintype.card R * Fintype.card Z)) * binaryWordWeight w := by
  apply liftX_weight_upper _ L hodd w
  intro q _
  exact zEntry_degree_upper a b invI invJ r z q

/-- The dual upper coefficient is independent of the original group size. -/
theorem exact_liftZ_weight_upper
    (L : ℕ) (hodd : L % 2 = 1) (w : Face G I J → F2) :
    binaryWordWeight
      (liftZ (TannerSubdivision.exactSquares a b invI invJ u v r z hA hB) L w) ≤
      (1 + ((L - 1) / 2) * (2 * Fintype.card U * Fintype.card V)) * binaryWordWeight w := by
  apply liftZ_weight_upper _ L hodd w
  intro q _
  exact xEntry_degree_upper a b invI invJ u v q

end ExactSubdivision
end FractionalDimension.TannerSeed
