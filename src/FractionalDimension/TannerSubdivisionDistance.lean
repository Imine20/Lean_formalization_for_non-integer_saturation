import FractionalDimension.SubdivisionDistance
import FractionalDimension.TannerFaceConeBounds

/-! Actual minimal-basis Tanner subdivision: genuine ordinary distance transfer,
with every local geometry condition proved from the same basis-row witness. -/
set_option maxHeartbeats 800000

namespace FractionalDimension.KPLocalRows
open Subdivision TannerSubdivision TannerSeed SquareGridCleaning
open scoped Classical
variable {n : ℕ} {CA CB : Submodule F2 (Fin n → F2)}
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Uniform distance-loss constant, fixed before the group and odd scale vary. -/
def subdivisionDistanceConstant (n : ℕ) : ℕ := coneControl (2*n^4)

section
variable (W : LocalRows CA CB) (a b : Fin n → G) (invI invJ : Fin n≃Fin n)
local notation "C" => W.squares a b invI invJ

/-- Every ordinary physical logical obeys the true LLWH lower estimate. The
only distance premise is the genuine ordinary distance of the actual seed;
links, edge coverage, face bounds and degree lower bounds are proved here. -/
theorem LocalRows.subdivided_distance_transfer (d : ℕ)
    (hseed : (TannerSeed.code a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).DistanceAtLeast d)
    (L : ℕ) (hodd : L % 2 = 1)
    (p : Pauli (Fintype.card (QSite C L)))
    (hp : (subdividedCode a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B L hodd).Logical p) :
    L*d ≤ subdivisionDistanceConstant n * pauliWeight p := by
  have horth : ∀ x z, (∑ q : Face G (Fin n) (Fin n), (C).HX x q * (C).HZ z q) = 0 :=
    seed_entries_orthogonal a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B
  have hs : (FiniteCSS.code (xEntry a b invI invJ W.u W.v) (zEntry a b invI invJ W.r W.z)
      (seed_matrices_commute a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B)).DistanceAtLeast d := by
    intro p hp
    apply hseed p
    simpa only [BinaryStabilizer.Logical,
      seed_stabilizer_eq_finiteCSS a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B] using hp
  have hc := exactSquares_faceEdgeCovered a b invI invJ W.u W.v W.r W.z
    W.orthogonal_A W.orthogonal_B W.u_full W.v_full W.r_full W.z_full
  exact ordinary_distance_transfer C horth
    (exactSquares_unique_path a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B)
    (fun x => (W.xLink_connected a b invI invJ x).preconnected)
    (fun z => (W.zLink_connected a b invI invJ z).preconnected)
    hc.1 hc.2 (2*n^4)
    (fun x => by simpa only [← Nat.card_eq_fintype_card] using W.xCone_faces_card_le a b invI invJ x)
    (fun z => by simpa only [← Nat.card_eq_fintype_card] using W.zCone_faces_card_le a b invI invJ z)
    (xEntry_degree_lower a b invI invJ W.u W.v W.r W.z W.u_full W.v_full W.r_full W.z_full)
    (zEntry_degree_lower a b invI invJ W.u W.v W.r W.z W.u_full W.v_full W.r_full W.z_full)
    d hs L hodd p hp

/-- Ordinary distance predicate for the actual code, with explicit fixed constant. -/
theorem LocalRows.subdivided_distanceAtLeast (d : ℕ)
    (hseed : (TannerSeed.code a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).DistanceAtLeast d)
    (L : ℕ) (hodd : L % 2 = 1) :
    (subdividedCode a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B L hodd).DistanceAtLeast
      ((L*d)/subdivisionDistanceConstant n) := by
  intro p hp
  have h := W.subdivided_distance_transfer a b invI invJ d hseed L hodd p hp
  have hK : 0 < subdivisionDistanceConstant n := by
    unfold subdivisionDistanceConstant coneControl
    omega
  calc
    _ ≤ (subdivisionDistanceConstant n * pauliWeight p)/subdivisionDistanceConstant n :=
      Nat.div_le_div_right h
    _ = _ := Nat.mul_div_right _ hK

end
end FractionalDimension.KPLocalRows
