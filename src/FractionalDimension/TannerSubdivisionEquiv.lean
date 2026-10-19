import FractionalDimension.SubdivisionHomologyEquiv
import FractionalDimension.TannerSubdivisionHomology

/-! Actual homology equivalences of the manuscript's edgewise sorted physical subdivision. -/
namespace FractionalDimension.TannerSubdivision
open TannerSeed TannerSubdivisionFibers Subdivision
universe u
variable {G I J U V R ZLoc : Type u} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]
variable (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
  (u : U → I → F2) (v : V → J → F2) (r : R → I → F2) (z : ZLoc → J → F2)
  (hA : ∀ ui ri, (∑ i : I, u ui i * r ri i) = 0)
  (hB : ∀ vi zi, (∑ j : J, v vi j * z zi j) = 0)
  (L : ℕ) (hodd : L % 2 = 1)
include hodd
local notation "Cₛ" => exactSquares a b invI invJ u v r z hA hB

/-- The actual pure-X homology equivalence, requiring only the original local
duality and odd scale, with no homology or rank-preservation input. -/
noncomputable def exactXHomologyEquiv :
    finiteXQuotient (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) ≃ₗ[F2]
      finiteXQuotient (physicalXMatrix a b invI invJ u v r z hA hB L)
        (physicalZMatrix a b invI invJ u v r z hA hB L) :=
  subdivisionXHomologyEquiv Cₛ (by
    intro x y
    exact seed_entries_orthogonal a b invI invJ u v r z hA hB x y)
    (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd

/-- The dual Z-sector is preserved by the same exact physical construction. -/
noncomputable def exactZHomologyEquiv :
    finiteZQuotient (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) ≃ₗ[F2]
      finiteZQuotient (physicalXMatrix a b invI invJ u v r z hA hB L)
        (physicalZMatrix a b invI invJ u v r z hA hB L) :=
  subdivisionZHomologyEquiv Cₛ (by
    intro x y
    exact seed_entries_orthogonal a b invI invJ u v r z hA hB x y)
    (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd

/-- Exact X-homology dimension preservation for the actual arbitrary odd scale. -/
theorem exactXHomology_finrank :
    Module.finrank F2 (finiteXQuotient (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)) =
      Module.finrank F2 (finiteXQuotient (physicalXMatrix a b invI invJ u v r z hA hB L)
        (physicalZMatrix a b invI invJ u v r z hA hB L)) :=
  (exactXHomologyEquiv a b invI invJ u v r z hA hB L hodd).finrank_eq

/-- Exact Z-homology dimension preservation, including all redundant named rows. -/
theorem exactZHomology_finrank :
    Module.finrank F2 (finiteZQuotient (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)) =
      Module.finrank F2 (finiteZQuotient (physicalXMatrix a b invI invJ u v r z hA hB L)
        (physicalZMatrix a b invI invJ u v r z hA hB L)) :=
  (exactZHomologyEquiv a b invI invJ u v r z hA hB L hodd).finrank_eq

/-- The equivalence transports classes by the actual previously constructed F1 map. -/
theorem exactXHomologyEquiv_toLinearMap :
    (exactXHomologyEquiv a b invI invJ u v r z hA hB L hodd).toLinearMap =
      exactXHomologyMap a b invI invJ u v r z hA hB L hodd := rfl

/-- The dual equivalence also has exactly its actual F1 class map. -/
theorem exactZHomologyEquiv_toLinearMap :
    (exactZHomologyEquiv a b invI invJ u v r z hA hB L hodd).toLinearMap =
      exactZHomologyMap a b invI invJ u v r z hA hB L hodd := rfl

end FractionalDimension.TannerSubdivision