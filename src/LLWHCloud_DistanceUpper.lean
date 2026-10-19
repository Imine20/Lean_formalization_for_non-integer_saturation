import FractionalDimension.TannerSubdivisionDimension
import FractionalDimension.TannerLiftWeight
import FractionalDimension.CSSDistance

namespace FractionalDimension.DistanceUpper
open Subdivision

noncomputable def finWord {Q : Type*} [Fintype Q] (w : Q → F2) :
    Fin (Fintype.card Q) → F2 := fun i => w ((Fintype.equivFin Q).symm i)

@[simp] theorem finWord_apply {Q : Type*} [Fintype Q] (w : Q → F2) (q : Q) :
    finWord w (Fintype.equivFin Q q) = w q := by simp [finWord]

theorem reindex_rowSpan {A B A' B' : Type*} (H : A → B → F2)
    (e : A' ≃ A) (f : B' ≃ B) (w : B → F2)
    (hw : w ∈ matrixRowSpan H) :
    (fun b => w (f b)) ∈ matrixRowSpan (fun a b => H (e a) (f b)) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    exact Submodule.subset_span ⟨e.symm a, by simp⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem finWord_rowSpan_iff {A Q : Type*} [Fintype A] [Fintype Q]
    (H : Matrix A Q F2) (w : Q → F2) :
    finWord w ∈ CSSDistance.rowSpace (FiniteCSS.onFin H) ↔ w ∈ matrixRowSpan H := by
  constructor
  · intro h
    have hh := reindex_rowSpan (FiniteCSS.onFin H) (Fintype.equivFin A)
      (Fintype.equivFin Q) (finWord w) h
    simpa only [FiniteCSS.onFin_entry, finWord_apply] using hh
  · intro h
    exact reindex_rowSpan H (Fintype.equivFin A).symm (Fintype.equivFin Q).symm w h

theorem finWord_cycle_iff {A Q : Type*} [Fintype A] [Fintype Q]
    (H : Matrix A Q F2) (w : Q → F2) :
    (FiniteCSS.onFin H).mulVec (finWord w) = 0 ↔
      ∀ a, (∑ q : Q, H a q * w q) = 0 := by
  have he (a : Fin (Fintype.card A)) :
      ((FiniteCSS.onFin H).mulVec (finWord w)) a =
        ∑ q : Q, H ((Fintype.equivFin A).symm a) q * w q := by
    change (∑ q, H ((Fintype.equivFin A).symm a) ((Fintype.equivFin Q).symm q) *
      w ((Fintype.equivFin Q).symm q)) = _
    exact (Fintype.equivFin Q).symm.sum_comp (fun q : Q => H ((Fintype.equivFin A).symm a) q * w q)
  constructor
  · intro h a
    have hh := congrFun h (Fintype.equivFin A a)
    simpa only [he, Equiv.symm_apply_apply, Pi.zero_apply] using hh
  · intro h
    funext a
    rw [he]
    exact h _

theorem logical_finWord_X_iff {X Q Z : Type*} [Fintype X] [Fintype Q] [Fintype Z]
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0)
    (w : Q → F2) :
    (FiniteCSS.code HX HZ h).Logical (finWord w, 0) ↔
      (∀ z, (∑ q, HZ z q * w q) = 0) ∧ w ∉ matrixRowSpan HX := by
  rw [FiniteCSS.code, CSSDistance.logical_pureX_iff, finWord_cycle_iff,
    finWord_rowSpan_iff]

theorem logical_finWord_Z_iff {X Q Z : Type*} [Fintype X] [Fintype Q] [Fintype Z]
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0)
    (w : Q → F2) :
    (FiniteCSS.code HX HZ h).Logical (0, finWord w) ↔
      (∀ x, (∑ q, HX x q * w q) = 0) ∧ w ∉ matrixRowSpan HZ := by
  rw [FiniteCSS.code, CSSDistance.logical_pureZ_iff, finWord_cycle_iff,
    finWord_rowSpan_iff]

theorem pure_weights {Q : Type*} [Fintype Q] (w : Q → F2) :
    pauliWeight (finWord w, 0) = binaryWordWeight w ∧
    pauliWeight (0, finWord w) = binaryWordWeight w := by
  classical
  have he : binaryWordWeight (finWord w) = binaryWordWeight w := by
    rw [binaryWordWeight_eq_sum, binaryWordWeight_eq_sum]
    exact (Fintype.equivFin Q).symm.sum_comp (fun q : Q => if w q ≠ 0 then (1 : ℕ) else 0)
  constructor
  · calc
      pauliWeight (finWord w, 0) = binaryWordWeight (finWord w) := by
        unfold pauliWeight binaryWordWeight
        apply congrArg Finset.card
        ext i
        simp [nonidentityAt]
      _ = binaryWordWeight w := he
  · calc
      pauliWeight (0, finWord w) = binaryWordWeight (finWord w) := by
        unfold pauliWeight binaryWordWeight
        apply congrArg Finset.card
        ext i
        simp [nonidentityAt]
      _ = binaryWordWeight w := he

theorem word_weight_le_card {Q : Type*} [Fintype Q] (w : Q → F2) :
    binaryWordWeight w ≤ Fintype.card Q := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

/-- The exact coefficient has the requested linear-in-scale form. -/
theorem upper_coefficient_le (L D : ℕ) (hodd : L % 2 = 1) :
    1 + ((L - 1) / 2) * D ≤ (D + 1) * L := by
  have hL : 1 ≤ L := by omega
  have hk : (L - 1) / 2 ≤ L :=
    (Nat.div_le_self (L - 1) 2).trans (Nat.sub_le L 1)
  nlinarith

/-- An ordinary seed logical supplies an actual ordinary physical logical on the
same quotient sites, with a bound depending only on original column degrees. -/
theorem physical_upper_witness
    {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]
    (C : TannerSquares X Q Z F)
    (horth : (Matrix.of C.HX) * (Matrix.of C.HZ).transpose = 0)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (D : ℕ)
    (hX : ∀ q, incidenceDegree C.HX q ≤ D)
    (hZ : ∀ q, incidenceDegree C.HZ q ≤ D)
    (hseed : (FiniteCSS.code C.HX C.HZ horth).HasLogical) :
    ∃ p : Pauli (Fintype.card (QSite C L)),
      (codeOfUniquePaths C (fun x z => by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
          using congrFun (congrFun horth x) z) hpaths L hodd).Logical p ∧
      pauliWeight p ≤ (1 + ((L - 1) / 2) * D) * Fintype.card Q := by
  obtain ⟨p, hp⟩ := hseed
  have hsplit := CSSDistance.logical_pure_component_weight
    (FiniteCSS.onFin C.HX) (FiniteCSS.onFin C.HZ)
    (FiniteCSS.onFin_orthogonal C.HX C.HZ horth) p hp
  let hphys := physical_matrices_commute_of_unique_paths C
    (fun x z => by simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
      using congrFun (congrFun horth x) z) hpaths L hodd
  rcases hsplit with ⟨hx, _⟩ | ⟨hz, _⟩
  · let w : Q → F2 := fun q => p.1 (Fintype.equivFin Q q)
    have hw : finWord w = p.1 := by funext i; simp [finWord, w]
    rw [← hw] at hx
    have hs := (logical_finWord_X_iff C.HX C.HZ horth w).mp hx
    have hl := liftX_preserves_nontrivial_cycle C L hodd w hs.1 hs.2
    refine ⟨(finWord (liftX C L w), 0),
      (logical_finWord_X_iff (HXsub C L) (HZsub C L) hphys _).mpr hl, ?_⟩
    rw [(pure_weights (liftX C L w)).1]
    exact (liftX_weight_upper C L hodd w D (fun q _ => hZ q)).trans
      (Nat.mul_le_mul_left _ (word_weight_le_card w))
  · let w : Q → F2 := fun q => p.2 (Fintype.equivFin Q q)
    have hw : finWord w = p.2 := by funext i; simp [finWord, w]
    rw [← hw] at hz
    have hs := (logical_finWord_Z_iff C.HX C.HZ horth w).mp hz
    have hl := liftZ_preserves_nontrivial_cycle C L hodd w hs.1 hs.2
    refine ⟨(0, finWord (liftZ C L w)),
      (logical_finWord_Z_iff (HXsub C L) (HZsub C L) hphys _).mpr hl, ?_⟩
    rw [(pure_weights (liftZ C L w)).2]
    exact (liftZ_weight_upper C L hodd w D (fun q _ => hX q)).trans
      (Nat.mul_le_mul_left _ (word_weight_le_card w))

end FractionalDimension.DistanceUpper

namespace FractionalDimension.TannerSubdivision
open TannerSeed Subdivision DistanceUpper
universe u
variable {G I J U V R ZLoc : Type u} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The actual Tanner seed ordinary logical gives an ordinary logical on the
actual frozen physical subdivision; the degree constant uses local row counts. -/
theorem actual_physical_upper_witness
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (L : ℕ) (hodd : L % 2 = 1)
    (hseed : (TannerSeed.code a b invI invJ u v r z hA hB).HasLogical) :
    ∃ p : Pauli (Fintype.card
      (QSite (exactSquares a b invI invJ u v r z hA hB) L)),
      (subdividedCode a b invI invJ u v r z hA hB L hodd).Logical p ∧
      pauliWeight p ≤
        (1 + ((L - 1) / 2) * max (2 * Fintype.card U * Fintype.card V)
          (2 * Fintype.card R * Fintype.card ZLoc)) * Fintype.card (Face G I J) := by
  have hs : (FiniteCSS.code (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
      (seed_matrices_commute a b invI invJ u v r z hA hB)).HasLogical := by
    obtain ⟨p, hp⟩ := hseed
    refine ⟨p, ?_⟩
    simpa only [BinaryStabilizer.Logical,
      seed_stabilizer_eq_finiteCSS a b invI invJ u v r z hA hB] using hp
  exact physical_upper_witness (exactSquares a b invI invJ u v r z hA hB)
    (seed_matrices_commute a b invI invJ u v r z hA hB)
    (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd _
    (fun q => (xEntry_degree_upper a b invI invJ u v q).trans (le_max_left _ _))
    (fun q => (zEntry_degree_upper a b invI invJ r z q).trans (le_max_right _ _)) hs

end FractionalDimension.TannerSubdivision
