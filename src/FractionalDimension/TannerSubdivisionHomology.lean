import FractionalDimension.SubdivisionHomology
import FractionalDimension.TannerSubdivision

/-!
# Closed chain and injective homology maps for the exact manuscript subdivision

The only algebraic inputs are the manuscript's local dual row relations.
Sorted pairing, unique path coverage, physical commutation, the outer chain
identity and injective homology transport are proved by imported theorems.
This module does not assert homology surjectivity or distance scaling.
-/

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

/-- Closed actual X-sector chain identity, without any extra path or subdivision input. -/
theorem exact_liftChecksX_boundary (c : (Bool × G × U × V) → F2) :
    (physicalXMatrix a b invI invJ u v r z hA hB L).transpose.mulVec
      (liftChecksX Cₛ L c) = liftX Cₛ L ((Matrix.transpose (Cₛ).HX).mulVec c) :=
  liftChecksX_boundary Cₛ (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd c

/-- Closed dual chain identity on the same physical code realization. -/
theorem exact_liftChecksZ_boundary (c : (Bool × G × R × ZLoc) → F2) :
    (physicalZMatrix a b invI invJ u v r z hA hB L).transpose.mulVec
      (liftChecksZ Cₛ L c) = liftZ Cₛ L ((Matrix.transpose (Cₛ).HZ).mulVec c) :=
  liftChecksZ_boundary Cₛ (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd c

/-- The actual pure-X homology map for the edgewise sorted manuscript construction. -/
noncomputable def exactXHomologyMap :
    finiteXQuotient (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) →ₗ[F2]
      finiteXQuotient (physicalXMatrix a b invI invJ u v r z hA hB L)
        (physicalZMatrix a b invI invJ u v r z hA hB L) :=
  liftXQuotient Cₛ (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd

/-- The actual pure-Z homology map, with both original physical sectors retained. -/
noncomputable def exactZHomologyMap :
    finiteZQuotient (xEntry a b invI invJ u v) (zEntry a b invI invJ r z) →ₗ[F2]
      finiteZQuotient (physicalXMatrix a b invI invJ u v r z hA hB L)
        (physicalZMatrix a b invI invJ u v r z hA hB L) :=
  liftZQuotient Cₛ (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd

/-- Every original X homology class remains distinct in the actual physical subdivision. -/
theorem exactXHomologyMap_injective :
    Function.Injective (exactXHomologyMap a b invI invJ u v r z hA hB L hodd) :=
  liftXQuotient_injective Cₛ (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd

/-- Every original Z homology class also remains distinct. -/
theorem exactZHomologyMap_injective :
    Function.Injective (exactZHomologyMap a b invI invJ u v r z hA hB L hodd) :=
  liftZQuotient_injective Cₛ (exactSquares_unique_path a b invI invJ u v r z hA hB) L hodd

end FractionalDimension.TannerSubdivision