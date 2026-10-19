import FractionalDimension.TannerLinkWeights
import FractionalDimension.TannerLinkTensor

namespace FractionalDimension.TannerLink
open TannerSeed TannerSubdivisionFibers TannerSubdivision Subdivision LocalCodes
open SupportMinimal LinkedSupport

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n m : ℕ} {U V R Z : Type*}

/-- Exact binary tensor support, including its group equation. -/
theorem ite_tensor_one (p : Prop) [Decidable p] (s t : F2) :
    (if p then s*t else 0) = 1 ↔ p ∧ s = 1 ∧ t = 1 := by
  rcases f2_eq_zero_or_one s with hs | hs <;>
    rcases f2_eq_zero_or_one t with ht | ht <;>
    by_cases hp : p <;> simp [hp, hs, ht]

/-- Every weight closed on the actual fibers is constant on one actual X support. -/
theorem x_weight_constant
    (a : Fin n → G) (b : Fin m → G) (invI : Fin n ≃ Fin n) (invJ : Fin m ≃ Fin m)
    (u : U → Fin n → F2) (v : V → Fin m → F2)
    (r : R → Fin n → F2) (z : Z → Fin m → F2)
    (A : Submodule F2 (Word n)) (B : Submodule F2 (Word m))
    (_hspanU : Submodule.span F2 (Set.range u) = A)
    (_hspanV : Submodule.span F2 (Set.range v) = B)
    (hspanR : Submodule.span F2 (Set.range r) = dual A)
    (hspanZ : Submodule.span F2 (Set.range z) = dual B)
    (_huFull : RowsFullSupport u) (_hvFull : RowsFullSupport v)
    (hrFull : RowsFullSupport r) (hzFull : RowsFullSupport z)
    (bit : Bool) (h : G) (ui : U) (vi : V)
    (hu : IsMinimal A (u ui)) (hv : IsMinimal B (v vi))
    (w : Face G (Fin n) (Fin m) → F2)
    (hclosed : ∀ y e, fiberWeight a b invI invJ u v r z w
      (bit,h,ui,vi) y e = 0)
    (f f' : Face G (Fin n) (Fin m))
    (hf : xEntry a b invI invJ u v (bit,h,ui,vi) f = 1)
    (hf' : xEntry a b invI invJ u v (bit,h,ui,vi) f' = 1) : w f = w f' := by
  rcases f with ⟨g,i,j⟩
  rcases f' with ⟨g',i',j'⟩
  cases bit with
  | false =>
    change (if h = g then u ui (i) * v vi (j) else 0) = 1 at hf
    change (if h = g' then u ui (i') * v vi (j') else 0) = 1 at hf'
    obtain ⟨hg,hi,hj⟩ := (ite_tensor_one _ _ _).mp hf
    obtain ⟨hg',hi',hj'⟩ := (ite_tensor_one _ _ _).mp hf'
    subst g
    subst g'
    exact tensor_weight_constant A B (u ui) (v vi) hu hv
      r z hspanR hspanZ (Equiv.refl _) (Equiv.refl _) (fun i j => w (h,i,j))
      (fun i hi zi => x00_column a b invI invJ u v r z w h ui vi hclosed hrFull i hi zi)
      (fun j hj ri => x00_row a b invI invJ u v r z w h ui vi hclosed hzFull j hj ri)
      i i' j j' hi hi' hj hj'
  | true =>
    change (if h = a i * g * b j then u ui (invI i) * v vi (invJ j) else 0) = 1 at hf
    change (if h = a i' * g' * b j' then u ui (invI i') * v vi (invJ j') else 0) = 1 at hf'
    obtain ⟨hg,hi,hj⟩ := (ite_tensor_one _ _ _).mp hf
    obtain ⟨hg',hi',hj'⟩ := (ite_tensor_one _ _ _).mp hf'
    have gg := (corner_eq_iff _ _ _ _).mp hg
    have gg' := (corner_eq_iff _ _ _ _).mp hg'
    subst g
    subst g'
    exact tensor_weight_constant A B (u ui) (v vi) hu hv
      r z hspanR hspanZ (invI) (invJ) (fun i j => w ((a i)⁻¹*h*(b j)⁻¹,i,j))
      (fun i hi zi => x11_column a b invI invJ u v r z w h ui vi hclosed hrFull i hi zi)
      (fun j hj ri => x11_row a b invI invJ u v r z w h ui vi hclosed hzFull j hj ri)
      i i' j j' hi hi' hj hj'
/-- Every weight closed on the actual fibers is constant on one actual Z support. -/
theorem z_weight_constant
    (a : Fin n → G) (b : Fin m → G) (invI : Fin n ≃ Fin n) (invJ : Fin m ≃ Fin m)
    (u : U → Fin n → F2) (v : V → Fin m → F2)
    (r : R → Fin n → F2) (z : Z → Fin m → F2)
    (A : Submodule F2 (Word n)) (B : Submodule F2 (Word m))
    (hspanU : Submodule.span F2 (Set.range u) = A)
    (hspanV : Submodule.span F2 (Set.range v) = B)
    (_hspanR : Submodule.span F2 (Set.range r) = dual A)
    (_hspanZ : Submodule.span F2 (Set.range z) = dual B)
    (huFull : RowsFullSupport u) (hvFull : RowsFullSupport v)
    (_hrFull : RowsFullSupport r) (_hzFull : RowsFullSupport z)
    (bit : Bool) (h : G) (ri : R) (zi : Z)
    (hr : IsMinimal (dual A) (r ri)) (hz : IsMinimal (dual B) (z zi))
    (w : Face G (Fin n) (Fin m) → F2)
    (hclosed : ∀ x e, fiberWeight a b invI invJ u v r z w
      x (bit,h,ri,zi) e = 0)
    (f f' : Face G (Fin n) (Fin m))
    (hf : zEntry a b invI invJ r z (bit,h,ri,zi) f = 1)
    (hf' : zEntry a b invI invJ r z (bit,h,ri,zi) f' = 1) : w f = w f' := by
  rcases f with ⟨g,i,j⟩
  rcases f' with ⟨g',i',j'⟩
  cases bit with
  | false =>
    change (if h = a i * g then r ri (invI i) * z zi (j) else 0) = 1 at hf
    change (if h = a i' * g' then r ri (invI i') * z zi (j') else 0) = 1 at hf'
    obtain ⟨hg,hi,hj⟩ := (ite_tensor_one _ _ _).mp hf
    obtain ⟨hg',hi',hj'⟩ := (ite_tensor_one _ _ _).mp hf'
    have gg := (left_eq_iff _ _ _).mp hg
    have gg' := (left_eq_iff _ _ _).mp hg'
    subst g
    subst g'
    exact tensor_weight_constant (dual A) (dual B) (r ri) (z zi) hr hz
      u v (by rw [dual_dual]; exact hspanU) (by rw [dual_dual]; exact hspanV) (invI) (Equiv.refl _) (fun i j => w ((a i)⁻¹*h,i,j))
      (fun i hi vi => z10_column a b invI invJ u v r z w h ri zi hclosed huFull i hi vi)
      (fun j hj ui => z10_row a b invI invJ u v r z w h ri zi hclosed hvFull j hj ui)
      i i' j j' hi hi' hj hj'
  | true =>
    change (if h = g * b j then r ri (i) * z zi (invJ j) else 0) = 1 at hf
    change (if h = g' * b j' then r ri (i') * z zi (invJ j') else 0) = 1 at hf'
    obtain ⟨hg,hi,hj⟩ := (ite_tensor_one _ _ _).mp hf
    obtain ⟨hg',hi',hj'⟩ := (ite_tensor_one _ _ _).mp hf'
    have gg := (right_eq_iff _ _ _).mp hg
    have gg' := (right_eq_iff _ _ _).mp hg'
    subst g
    subst g'
    exact tensor_weight_constant (dual A) (dual B) (r ri) (z zi) hr hz
      u v (by rw [dual_dual]; exact hspanU) (by rw [dual_dual]; exact hspanV) (Equiv.refl _) (invJ) (fun i j => w (h*(b j)⁻¹,i,j))
      (fun i hi vi => z01_column a b invI invJ u v r z w h ri zi hclosed huFull i hi vi)
      (fun j hj ui => z01_row a b invI invJ u v r z w h ri zi hclosed hvFull j hj ui)
      i i' j j' hi hi' hj hj'

theorem word_has_one {k : ℕ} (w : Word k) (hw : w ≠ 0) : ∃ i, w i = 1 := by
  by_contra hn
  apply hw
  funext i
  rcases f2_eq_zero_or_one (w i) with hi | hi
  · exact hi
  · exact False.elim (hn ⟨i,hi⟩)

end FractionalDimension.TannerLink

namespace FractionalDimension.TannerSubdivision
open TannerSeed TannerLink Subdivision LocalCodes SupportMinimal LinkedSupport

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n m : ℕ} {U V R Z : Type*}

/-- Connectivity of every actual X seed-check link for the manuscript's
edgewise sorted pairing. Local coordinates have the exact scope Fin n and Fin m. -/
theorem actual_xLink_connected
    (a : Fin n → G) (b : Fin m → G) (invI : Fin n ≃ Fin n) (invJ : Fin m ≃ Fin m)
    (u : U → Fin n → F2) (v : V → Fin m → F2)
    (r : R → Fin n → F2) (z : Z → Fin m → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0)
    (A : Submodule F2 (Word n)) (B : Submodule F2 (Word m))
    (hspanU : Submodule.span F2 (Set.range u) = A)
    (hspanV : Submodule.span F2 (Set.range v) = B)
    (hspanR : Submodule.span F2 (Set.range r) = dual A)
    (hspanZ : Submodule.span F2 (Set.range z) = dual B)
    (hminU : ∀ ui, IsMinimal A (u ui)) (hminV : ∀ vi, IsMinimal B (v vi))
    (_hminR : ∀ ri, IsMinimal (dual A) (r ri)) (_hminZ : ∀ zi, IsMinimal (dual B) (z zi))
    (huFull : RowsFullSupport u) (hvFull : RowsFullSupport v)
    (hrFull : RowsFullSupport r) (hzFull : RowsFullSupport z)
    (x : Bool × G × U × V) :
    (xLinkGraph (exactSquares a b invI invJ u v r z hA hB) x).Connected := by
  classical
  rcases x with ⟨bit,h,ui,vi⟩
  let C := exactSquares a b invI invJ u v r z hA hB
  haveI : Nonempty {q // C.HX (bit,h,ui,vi) q = 1} := by
    obtain ⟨i,hi⟩ := word_has_one (u ui) (hminU ui).2.1
    obtain ⟨j,hj⟩ := word_has_one (v vi) (hminV vi).2.1
    cases bit
    · exact ⟨⟨(h,i,j), by simp [C, exactSquares, edgewiseSquares, xEntry, x00, hi, hj]⟩⟩
    · let ii := invI.symm i
      let jj := invJ.symm j
      refine ⟨⟨((a ii)⁻¹*h*(b jj)⁻¹,ii,jj), ?_⟩⟩
      simp [C, exactSquares, edgewiseSquares, xEntry, x11, ii, jj, mul_assoc, hi, hj]
  apply support_graph_connected_of_weights (fun q => C.HX (bit,h,ui,vi) q = 1)
    (xLinkGraph C (bit,h,ui,vi))
  intro w hw f f'
  apply x_weight_constant a b invI invJ u v r z A B hspanU hspanV hspanR hspanZ
    huFull hvFull hrFull hzFull bit h ui vi (hminU ui) (hminV vi) w ?_
    f.val f'.val f.property f'.property
  intro y e
  letI : LinearOrder (Face G (Fin n) (Fin m)) := faceLabelOrder
  apply sorted_fiber_weight_zero (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
    fullSharedEdgeTag (full_shared_edge_card_even a b invI invJ u v r z hA hB) w
    (bit,h,ui,vi) y e
  intro k
  let f0 : SquareID a b invI invJ u v r z := ⟨(bit,h,ui,vi),y,e,k⟩
  exact hw ⟨C.q0 f0, C.xq0 f0⟩ ⟨C.q1 f0, C.xq1 f0⟩
    ⟨f0,rfl,Or.inl ⟨rfl,rfl⟩⟩

/-- Connectivity of every actual Z seed-check link for the manuscript's
edgewise sorted pairing. Local coordinates have the exact scope Fin n and Fin m. -/
theorem actual_zLink_connected
    (a : Fin n → G) (b : Fin m → G) (invI : Fin n ≃ Fin n) (invJ : Fin m ≃ Fin m)
    (u : U → Fin n → F2) (v : V → Fin m → F2)
    (r : R → Fin n → F2) (z : Z → Fin m → F2)
    (hA : ∀ ui ri, (∑ i, u ui i * r ri i) = 0)
    (hB : ∀ vi zi, (∑ j, v vi j * z zi j) = 0)
    (A : Submodule F2 (Word n)) (B : Submodule F2 (Word m))
    (hspanU : Submodule.span F2 (Set.range u) = A)
    (hspanV : Submodule.span F2 (Set.range v) = B)
    (hspanR : Submodule.span F2 (Set.range r) = dual A)
    (hspanZ : Submodule.span F2 (Set.range z) = dual B)
    (_hminU : ∀ ui, IsMinimal A (u ui)) (_hminV : ∀ vi, IsMinimal B (v vi))
    (hminR : ∀ ri, IsMinimal (dual A) (r ri)) (hminZ : ∀ zi, IsMinimal (dual B) (z zi))
    (huFull : RowsFullSupport u) (hvFull : RowsFullSupport v)
    (hrFull : RowsFullSupport r) (hzFull : RowsFullSupport z)
    (y : Bool × G × R × Z) :
    (zLinkGraph (exactSquares a b invI invJ u v r z hA hB) y).Connected := by
  classical
  rcases y with ⟨bit,h,ri,zi⟩
  let C := exactSquares a b invI invJ u v r z hA hB
  haveI : Nonempty {q // C.HZ (bit,h,ri,zi) q = 1} := by
    obtain ⟨i,hi⟩ := word_has_one (r ri) (hminR ri).2.1
    obtain ⟨j,hj⟩ := word_has_one (z zi) (hminZ zi).2.1
    cases bit
    · let ii := invI.symm i
      refine ⟨⟨((a ii)⁻¹*h,ii,j), ?_⟩⟩
      simp [C, exactSquares, edgewiseSquares, zEntry, z10, ii, hi, hj]
    · let jj := invJ.symm j
      refine ⟨⟨(h*(b jj)⁻¹,i,jj), ?_⟩⟩
      simp [C, exactSquares, edgewiseSquares, zEntry, z01, jj, mul_assoc, hi, hj]
  apply support_graph_connected_of_weights (fun q => C.HZ (bit,h,ri,zi) q = 1)
    (zLinkGraph C (bit,h,ri,zi))
  intro w hw f f'
  apply z_weight_constant a b invI invJ u v r z A B hspanU hspanV hspanR hspanZ
    huFull hvFull hrFull hzFull bit h ri zi (hminR ri) (hminZ zi) w ?_
    f.val f'.val f.property f'.property
  intro x e
  letI : LinearOrder (Face G (Fin n) (Fin m)) := faceLabelOrder
  apply sorted_fiber_weight_zero (xEntry a b invI invJ u v) (zEntry a b invI invJ r z)
    fullSharedEdgeTag (full_shared_edge_card_even a b invI invJ u v r z hA hB) w
    x (bit,h,ri,zi) e
  intro k
  let f0 : SquareID a b invI invJ u v r z := ⟨x,(bit,h,ri,zi),e,k⟩
  exact hw ⟨C.q0 f0, C.zq0 f0⟩ ⟨C.q1 f0, C.zq1 f0⟩
    ⟨f0,rfl,Or.inl ⟨rfl,rfl⟩⟩

end FractionalDimension.TannerSubdivision
