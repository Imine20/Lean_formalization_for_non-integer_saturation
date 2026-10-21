import FractionalDimension.FiniteCSSCodeDimension
import FractionalDimension.TannerSubdivisionEquiv
import FractionalDimension.SubdivisionCode

/-! Exact encoded-qubit preservation for the manuscript's actual physical subdivision. -/
namespace FractionalDimension.TannerSubdivision
open TannerSeed Subdivision
universe u
variable {G I J U V R ZLoc : Type u} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
variable (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
  (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
  (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)

include hA hB

omit [DecidableEq I] [DecidableEq J] [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc] in
/-- The original four-corner Tanner matrices commute by their actual local duality. -/
theorem seed_matrices_commute :
    let HX : Matrix (Bool × G × U × V) (Face G I J) F2 := xEntry a b invI invJ u v
    let HZ : Matrix (Bool × G × R × ZLoc) (Face G I J) F2 := zEntry a b invI invJ r z
    HX * HZ.transpose = 0 := by
  ext x y
  change (∑ f : Face G I J, xEntry a b invI invJ u v x f *
    zEntry a b invI invJ r z y f) = 0
  exact seed_entries_orthogonal a b invI invJ u v r z hA hB x y

omit [DecidableEq I] [DecidableEq J] in
/-- The two seed constructors have exactly the same stabilizer, including every
redundant named row; the equality follows from the concrete row reindexing. -/
theorem seed_stabilizer_eq_finiteCSS :
    (TannerSeed.code a b invI invJ u v r z hA hB).stabilizer =
      (FiniteCSS.code (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
        (seed_matrices_commute a b invI invJ u v r z hA hB)).stabilizer := by
  classical
  let E := Equiv.sumCongr (Fintype.equivFin (Bool × G × U × V))
    (Fintype.equivFin (Bool × G × R × ZLoc))
  have hrow (i : Sum (Bool × G × U × V) (Bool × G × R × ZLoc)) :
      CSSMatrices.row (FiniteCSS.onFin (xEntry a b invI invJ u v))
        (FiniteCSS.onFin (zEntry a b invI invJ r z)) (E i) =
          generator a b invI invJ u v r z i := by
    cases i with
    | inl x =>
      apply Prod.ext
      · funext q
        simp [E, CSSMatrices.row, FiniteCSS.onFin, generator, faceVector]
      · rfl
    | inr y =>
      apply Prod.ext
      · rfl
      · funext q
        simp [E, CSSMatrices.row, FiniteCSS.onFin, generator, faceVector]
  change Submodule.span F2 (Set.range (generator a b invI invJ u v r z)) =
    Submodule.span F2 (Set.range (CSSMatrices.row
      (FiniteCSS.onFin (xEntry a b invI invJ u v))
      (FiniteCSS.onFin (zEntry a b invI invJ r z))))
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨E i, hrow i⟩
  · rintro ⟨j, rfl⟩
    exact ⟨E.symm j, by rw [← hrow (E.symm j), E.apply_symm_apply]⟩

omit [DecidableEq I] [DecidableEq J] in
/-- The actual manuscript seed's encoded dimension equals its genuine pure-X homology. -/
theorem seed_encodedQubits_eq_xHomology_finrank :
    (TannerSeed.code a b invI invJ u v r z hA hB).encodedQubits =
      Module.finrank F2 (finiteXQuotient (xEntry a b invI invJ u v)
        (zEntry a b invI invJ r z)) := by
  unfold BinaryStabilizer.encodedQubits
  rw [seed_stabilizer_eq_finiteCSS a b invI invJ u v r z hA hB]
  exact FiniteCSSCodeDimension.encodedQubits_eq_finiteXQuotient_finrank
    (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
    (seed_matrices_commute a b invI invJ u v r z hA hB)

/-- Exact k preservation for arbitrary odd scale and the same edgewise-sorted
physical code; no rank, code-identification, or homology hypothesis is added. -/
theorem subdivided_encodedQubits_eq_seed (L : ℕ) (hodd : L % 2 = 1) :
    (subdividedCode a b invI invJ u v r z hA hB L hodd).encodedQubits =
      (TannerSeed.code a b invI invJ u v r z hA hB).encodedQubits := by
  change (FiniteCSS.code (physicalXMatrix a b invI invJ u v r z hA hB L)
    (physicalZMatrix a b invI invJ u v r z hA hB L)
    (exact_physical_matrices_commute a b invI invJ u v r z hA hB L hodd)).encodedQubits = _
  rw [FiniteCSSCodeDimension.encodedQubits_eq_finiteXQuotient_finrank]
  rw [← exactXHomology_finrank a b invI invJ u v r z hA hB L hodd]
  exact (seed_encodedQubits_eq_xHomology_finrank a b invI invJ u v r z hA hB).symm

/-- Nonvacuity of the ordinary logical Pauli sector is preserved exactly. -/
theorem subdivided_hasLogical_iff_seed (L : ℕ) (hodd : L % 2 = 1) :
    (subdividedCode a b invI invJ u v r z hA hB L hodd).HasLogical ↔
      (TannerSeed.code a b invI invJ u v r z hA hB).HasLogical := by
  rw [← BinaryStabilizer.encodedQubits_pos_iff_hasLogical,
    ← BinaryStabilizer.encodedQubits_pos_iff_hasLogical,
    subdivided_encodedQubits_eq_seed a b invI invJ u v r z hA hB L hodd]

end FractionalDimension.TannerSubdivision