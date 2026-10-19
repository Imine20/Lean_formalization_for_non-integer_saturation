import FractionalDimension.SubdivisionEdgeEdge
import FractionalDimension.SubdivisionEdgeInterior
import FractionalDimension.SubdivisionUnit
import FractionalDimension.TannerSubdivision

/-!
# Global commutation of the manuscript's actual odd-square subdivision

The matrices use the quotient by original vertex and incidence-edge IDs.
Every shared physical incidence is counted once. All nine X/Z site blocks
are proved geometrically; the strict edge block uses the proved unique
coverage of each original path by its sorted paired face corner.
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*} [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- All physical row blocks commute after actual gluing of a paired Tanner
square complex. The original orthogonality handles precisely the unit scale. -/
theorem physical_rows_orthogonal_of_unique_paths (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) (x : XSite C L) (z : ZSite C L) :
    (∑ q : QSite C L, HXsub C L x q * HZsub C L z q) = 0 := by
  by_cases hunit : L = 1
  · subst L
    exact unit_physical_rows_orthogonal C horth x z
  have hL : 1 < L := by omega
  rcases xSite_normal_form C L hodd x with ⟨ox, hx⟩ |
      ⟨e, t, ht0, htL, _, hx⟩ | ⟨f, p, hp, hp0, hp1, hx⟩ <;>
    rcases zSite_normal_form C L hodd z with ⟨oz, hz⟩ |
      ⟨d, s, hs0, hsL, _, hz⟩ | ⟨g, r, hr, hr0, hr1, hz⟩
  · exact oldX_oldZ_physical_rows_orthogonal C L hL x z ox oz hx hz
  · exact oldX_zEdge_physical_rows_orthogonal C L hL x z ox d s hs0 hsL hx hz
  · exact oldX_interior_physical_rows_orthogonal C L hodd x z ox g r hr hx hz
  · exact xEdge_oldZ_physical_rows_orthogonal C L hL x z e t ht0 htL oz hx hz
  · exact xEdge_zEdge_physical_rows_orthogonal C L hodd hpaths x z e d t s ht0 htL hs0 hsL hx hz
  · exact xEdge_Zinterior_physical_rows_orthogonal C L hodd x z e t ht0 htL g r hr hx hz
  · exact interior_oldZ_physical_rows_orthogonal C L hodd x z f p hp oz hx hz
  · exact Xinterior_zEdge_physical_rows_orthogonal C L hodd x z f p hp d s hs0 hsL hx hz
  · exact interior_physical_rows_orthogonal C L hodd x z f g p r hp hr hx hz

/-- Global CSS commutation on the deduplicated physical quotient. -/
theorem physical_matrices_commute_of_unique_paths (C : TannerSquares X Q Z F)
    (horth : ∀ x z, (∑ q : Q, C.HX x q * C.HZ z q) = 0)
    (hpaths : ∀ (x : X) (q : Q) (z : Z), C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)
    (L : ℕ) (hodd : L % 2 = 1) : HXsub C L * (HZsub C L).transpose = 0 := by
  ext x z
  exact physical_rows_orthogonal_of_unique_paths C horth hpaths L hodd x z

end FractionalDimension.Subdivision

namespace FractionalDimension.TannerSubdivision
open TannerSeed TannerSubdivisionFibers Subdivision
variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Exact sorted manuscript faces cover each original Tanner path once. -/
theorem exactSquares_unique_path
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (x : Bool × G × U × V) (q : Face G I J) (y : Bool × G × R × ZLoc)
    (hx : xEntry a b invI invJ u v x q = 1) (hz : zEntry a b invI invJ r z y q = 1) :
    ∃! p : SquareID a b invI invJ u v r z × Fin 2,
      PathMatch (exactSquares a b invI invJ u v r z hA hB) x q y p := by
  letI : LinearOrder (Face G I J) := faceLabelOrder
  exact edgewise_unique_path _ _ fullSharedEdgeTag
    (full_shared_edge_card_even a b invI invJ u v r z hA hB) x q y hx hz

variable [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

/-- The actual manuscript odd-square subdivision matrices commute for every
odd positive scale. Local duality proves both seed and every fiber parity;
subdivided commutation and LLWH conclusions are not inputs. -/
theorem exact_physical_matrices_commute
    (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (u : U → I → F2) (v : V → J → F2)
    (r : R → I → F2) (z : ZLoc → J → F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
    (L : ℕ) (hodd : L % 2 = 1) :
    physicalXMatrix a b invI invJ u v r z hA hB L *
      (physicalZMatrix a b invI invJ u v r z hA hB L).transpose = 0 := by
  apply physical_matrices_commute_of_unique_paths
  · exact seed_entries_orthogonal a b invI invJ u v r z hA hB
  · exact exactSquares_unique_path a b invI invJ u v r z hA hB
  · exact hodd

end FractionalDimension.TannerSubdivision