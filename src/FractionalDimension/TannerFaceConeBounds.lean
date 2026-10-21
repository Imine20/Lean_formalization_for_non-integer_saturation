import FractionalDimension.TannerMinimalBasisLinks
import FractionalDimension.TannerLiftWeight
import FractionalDimension.SubdivisionFaceMultiplicity

/-! Actual uniform face-cone counts. Each old row forgets only its forced group
coordinate, and unique paths inject faces into a real row and opposite column.
All constants are independent of group cardinality and subdivision side length. -/
namespace FractionalDimension.TannerFaceConeBounds
open scoped Classical
open TannerSeed TannerSubdivision Subdivision LocalCodes

/-- A forced group coordinate makes row support inject into occurrence pairs. -/
theorem row_support_card_le_occurrences {G I J : Type*}
    [Fintype G] [Fintype I] [Fintype J]
    (row : Face G I J → F2) (endpoint : I → J → G)
    (hforced : ∀ f, row f = 1 → f.1 = endpoint f.2.1 f.2.2) :
    Fintype.card {f : Face G I J // row f = 1} ≤ Fintype.card I * Fintype.card J := by
  classical
  have hi : Function.Injective (fun f : {f : Face G I J // row f = 1} => f.val.2) := by
    rintro ⟨⟨g,i,j⟩, hg⟩ ⟨⟨h,i',j'⟩, hh⟩ heq
    have hij : i=i' ∧ j=j' := Prod.mk.inj heq
    rcases hij with ⟨rfl,rfl⟩
    apply Subtype.ext
    exact Prod.ext ((hforced (g,i,j) hg).trans (hforced (h,i,j) hh).symm) rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective _ hi

variable {G I J U V R ZLoc : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc]

omit [DecidableEq I] [DecidableEq J] [Fintype U] [Fintype V] in
/-- Both actual X corner formulas have at most one group value per occurrence pair. -/
theorem x_row_support_card_le (a : I → G) (b : J → G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (x : Bool×G×U×V) :
    Fintype.card {f : Face G I J // xEntry a b invI invJ u v x f=1} ≤
      Fintype.card I * Fintype.card J := by
  apply row_support_card_le_occurrences _
    (fun i j => if x.1 then (a i)⁻¹*x.2.1*(b j)⁻¹ else x.2.1)
  rintro ⟨g,i,j⟩ hx
  rcases x with ⟨bit,h,ui,vi⟩
  cases bit
  · simp only [xEntry, Bool.false_eq_true, ↓reduceIte, x00] at hx ⊢
    split_ifs at hx with hg
    · exact hg.symm
    · exact (zero_ne_one hx).elim
  · simp only [xEntry, ↓reduceIte, x11] at hx ⊢
    split_ifs at hx with hg
    · exact (TannerLink.corner_eq_iff h (a i) (b j) g).mp hg
    · exact (zero_ne_one hx).elim

omit [DecidableEq I] [DecidableEq J] [Fintype R] [Fintype ZLoc] in
/-- The two actual Z corner formulas likewise force the original group coordinate. -/
theorem z_row_support_card_le (a : I → G) (b : J → G) (invI : I≃I) (invJ : J≃J)
    (r : R→I→F2) (z : ZLoc→J→F2) (y : Bool×G×R×ZLoc) :
    Fintype.card {f : Face G I J // zEntry a b invI invJ r z y f=1} ≤
      Fintype.card I * Fintype.card J := by
  apply row_support_card_le_occurrences _
    (fun i j => if y.1 then y.2.1*(b j)⁻¹ else (a i)⁻¹*y.2.1)
  rintro ⟨g,i,j⟩ hy
  rcases y with ⟨bit,h,ri,zi⟩
  cases bit
  · simp only [zEntry, Bool.false_eq_true, ↓reduceIte, z10] at hy ⊢
    split_ifs at hy with hg
    · exact (TannerLink.left_eq_iff h (a i) g).mp hg
    · exact (zero_ne_one hy).elim
  · simp only [zEntry, ↓reduceIte, z01] at hy ⊢
    split_ifs at hy with hg
    · exact (TannerLink.right_eq_iff h (b j) g).mp hg
    · exact (zero_ne_one hy).elim

section Actual
variable (a : I→G) (b : J→G) (invI : I≃I) (invJ : J≃J)
    (u : U→I→F2) (v : V→J→F2) (r : R→I→F2) (z : ZLoc→J→F2)
    (hA : ∀ ui ri, (∑ i : I, u ui i*r ri i)=0)
    (hB : ∀ vi zi, (∑ j : J, v vi j*z zi j)=0)
local notation "C" => exactSquares a b invI invJ u v r z hA hB
include hA hB

/-- Actual X-owned face count has a uniform explicit bound from local row labels. -/
theorem exact_x_faces_card_le (x : Bool×G×U×V) :
    Fintype.card {f : SquareID a b invI invJ u v r z // (C).x f=x} ≤
      (Fintype.card I*Fintype.card J)*(2*Fintype.card R*Fintype.card ZLoc) := by
  classical
  have h := x_faces_card_le_degree_product C
    (exactSquares_unique_path a b invI invJ u v r z hA hB) x
    (Fintype.card I*Fintype.card J) (2*Fintype.card R*Fintype.card ZLoc)
    (by
      have hs := x_row_support_card_le a b invI invJ u v x
      dsimp only [TannerSubdivision.exactSquares, Subdivision.edgewiseSquares]
      have hcard (i j : Fintype {q : Face G I J // xEntry a b invI invJ u v x q = 1}) :
          @Fintype.card {q : Face G I J // xEntry a b invI invJ u v x q = 1} i =
          @Fintype.card {q : Face G I J // xEntry a b invI invJ u v x q = 1} j := by
        exact @Fintype.card_congr _ _ i j (Equiv.refl _)
      calc
        _ = _ := hcard _ _
        _ ≤ _ := hs)
    (by
      intro q
      have hs : Fintype.card {w : Bool × G × R × ZLoc // zEntry a b invI invJ r z w q = 1} ≤ 2*Fintype.card R*Fintype.card ZLoc := by
        simpa only [Fintype.card_subtype, incidenceDegree] using zEntry_degree_upper a b invI invJ r z q
      dsimp only [TannerSubdivision.exactSquares, Subdivision.edgewiseSquares]
      have hcard (i j : Fintype {w : Bool × G × R × ZLoc // zEntry a b invI invJ r z w q = 1}) :
          @Fintype.card {w : Bool × G × R × ZLoc // zEntry a b invI invJ r z w q = 1} i =
          @Fintype.card {w : Bool × G × R × ZLoc // zEntry a b invI invJ r z w q = 1} j := by
        exact @Fintype.card_congr _ _ i j (Equiv.refl _)
      calc
        _ = _ := hcard _ _
        _ ≤ _ := hs)
  simpa only [← Nat.card_eq_fintype_card] using h

/-- The dual actual face count uses the original primal local row labels. -/
theorem exact_z_faces_card_le (y : Bool×G×R×ZLoc) :
    Fintype.card {f : SquareID a b invI invJ u v r z // (C).z f=y} ≤
      (Fintype.card I*Fintype.card J)*(2*Fintype.card U*Fintype.card V) := by
  classical
  have h := z_faces_card_le_degree_product C
    (exactSquares_unique_path a b invI invJ u v r z hA hB) y
    (Fintype.card I*Fintype.card J) (2*Fintype.card U*Fintype.card V)
    (by
      have hs := z_row_support_card_le a b invI invJ r z y
      dsimp only [TannerSubdivision.exactSquares, Subdivision.edgewiseSquares]
      have hcard (i j : Fintype {q : Face G I J // zEntry a b invI invJ r z y q = 1}) :
          @Fintype.card {q : Face G I J // zEntry a b invI invJ r z y q = 1} i =
          @Fintype.card {q : Face G I J // zEntry a b invI invJ r z y q = 1} j := by
        exact @Fintype.card_congr _ _ i j (Equiv.refl _)
      calc
        _ = _ := hcard _ _
        _ ≤ _ := hs)
    (by
      intro q
      have hs : Fintype.card {w : Bool × G × U × V // xEntry a b invI invJ u v w q = 1} ≤ 2*Fintype.card U*Fintype.card V := by
        simpa only [Fintype.card_subtype, incidenceDegree] using xEntry_degree_upper a b invI invJ u v q
      dsimp only [TannerSubdivision.exactSquares, Subdivision.edgewiseSquares]
      have hcard (i j : Fintype {w : Bool × G × U × V // xEntry a b invI invJ u v w q = 1}) :
          @Fintype.card {w : Bool × G × U × V // xEntry a b invI invJ u v w q = 1} i =
          @Fintype.card {w : Bool × G × U × V // xEntry a b invI invJ u v w q = 1} j := by
        exact @Fintype.card_congr _ _ i j (Equiv.refl _)
      calc
        _ = _ := hcard _ _
        _ ≤ _ := hs)
  simpa only [← Nat.card_eq_fintype_card] using h
end Actual

/-- Every actual local binary subspace has at most its coordinate dimension. -/
theorem local_finrank_le {n : ℕ} (A : Submodule F2 (Fin n → F2)) : Module.finrank F2 A ≤ n := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le A
end FractionalDimension.TannerFaceConeBounds

namespace FractionalDimension.KPLocalRows
open Subdivision TannerFaceConeBounds
variable {n : ℕ} {CA CB : Submodule F2 (Fin n → F2)}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
section
variable (W : LocalRows CA CB) (a b : Fin n → G) (invI invJ : Fin n≃Fin n)
local notation "C" => W.squares a b invI invJ

/-- The actual basis-row X cone has at most 2*n^4 faces, uniformly in G and L. -/
theorem LocalRows.xCone_faces_card_le
    (x : Bool×G×Fin (Module.finrank F2 CA)×Fin (Module.finrank F2 CB)) :
    Fintype.card {f // (C).x f=x} ≤ 2*n^4 := by
  have h := exact_x_faces_card_le a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B x
  simp only [Fintype.card_fin] at h
  have hcol : 2*Module.finrank F2 (GKDistance.binaryDual CA)*Module.finrank F2 (GKDistance.binaryDual CB) ≤ 2*n*n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (local_finrank_le _)) (local_finrank_le _)
  have hh : n*n*(2*Module.finrank F2 (GKDistance.binaryDual CA)*Module.finrank F2 (GKDistance.binaryDual CB)) ≤ 2*n^4 := calc
    _ ≤ n*n*(2*n*n) := Nat.mul_le_mul_left (n*n) hcol
    _ = 2*n^4 := by ring
  dsimp only [LocalRows.squares]
  have hcard (i j : Fintype {f : TannerSubdivision.SquareID a b invI invJ W.u W.v W.r W.z // (TannerSubdivision.exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).x f = x}) :
      @Fintype.card {f : TannerSubdivision.SquareID a b invI invJ W.u W.v W.r W.z // (TannerSubdivision.exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).x f = x} i =
      @Fintype.card {f : TannerSubdivision.SquareID a b invI invJ W.u W.v W.r W.z // (TannerSubdivision.exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).x f = x} j := by
    exact @Fintype.card_congr _ _ i j (Equiv.refl _)
  calc
    _ = _ := hcard _ _
    _ ≤ _ := h.trans hh

/-- The same fixed face bound holds for every actual basis-row Z cone. -/
theorem LocalRows.zCone_faces_card_le
    (y : Bool×G×Fin (Module.finrank F2 (GKDistance.binaryDual CA))×Fin (Module.finrank F2 (GKDistance.binaryDual CB))) :
    Fintype.card {f // (C).z f=y} ≤ 2*n^4 := by
  have h := exact_z_faces_card_le a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B y
  simp only [Fintype.card_fin] at h
  have hcol : 2*Module.finrank F2 CA*Module.finrank F2 CB ≤ 2*n*n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (local_finrank_le _)) (local_finrank_le _)
  have hh : n*n*(2*Module.finrank F2 CA*Module.finrank F2 CB) ≤ 2*n^4 := calc
    _ ≤ n*n*(2*n*n) := Nat.mul_le_mul_left (n*n) hcol
    _ = 2*n^4 := by ring
  dsimp only [LocalRows.squares]
  have hcard (i j : Fintype {f : TannerSubdivision.SquareID a b invI invJ W.u W.v W.r W.z // (TannerSubdivision.exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).z f = y}) :
      @Fintype.card {f : TannerSubdivision.SquareID a b invI invJ W.u W.v W.r W.z // (TannerSubdivision.exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).z f = y} i =
      @Fintype.card {f : TannerSubdivision.SquareID a b invI invJ W.u W.v W.r W.z // (TannerSubdivision.exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B).z f = y} j := by
    exact @Fintype.card_congr _ _ i j (Equiv.refl _)
  calc
    _ = _ := hcard _ _
    _ ≤ _ := h.trans hh
end
end FractionalDimension.KPLocalRows
