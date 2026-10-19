import FractionalDimension.CongruenceRouter
import FractionalDimension.CompletedStages

/-!
# Coordinate router continuity in the actual licensed quotient

Stage counts are computed from the genuine doubled integer stage positions.
Each label change is licensed at the crossed actual carrier wall; face boundary
identities hold at the geometric endpoints, not just abstract stage counts.
-/

namespace FractionalDimension.CarrierRouter

open CarrierGeometry

@[simp] theorem completedStages_full (S : SubdivisionData) :
    completedStages S (2*S.length) = S.ratios.length := by
  classical
  have hfull : Finset.univ.filter (fun i : Fin S.ratios.length =>
      2*stageCoordinate S.ratios (i.val+1) ≤ 2*S.length) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    have h := stageCoordinate_lt_length S (i.val+1) (by have := i.isLt; omega)
    omega
  simp only [completedStages, hfull, Finset.card_univ, Fintype.card_fin]

/-- A carrier-cell center lies between even stage positions, so its label is
the lower-left sheet label prescribed in the original construction. -/
theorem completedStages_even_odd (S : SubdivisionData) (X : ℕ) :
    completedStages S (2*X) = completedStages S (2*X+1) := by
  by_contra hne
  obtain ⟨i,hi,hstage⟩ := completedStages_change_at_stage S (2*X) hne
  omega

noncomputable def coordinateSheetRouter {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (X Y : ℕ) : H ≃ H :=
  sheetRouter encode A B (completedStages S X) (completedStages S Y)

theorem sheetRouter_succ_k_licensed {H : Type*} {b : ℕ} {js : List ℕ}
    (encode : H ≃ DigitWord b js.length) (A B : PrefixPermutation b js.length)
    (h k X Y : ℕ) (hk : k < js.length)
    (hgate : GateAt js ⟨k,hk⟩ X ∨ GateAt js ⟨k,hk⟩ Y) (g : H) :
    LicensedSheetStep encode X Y (sheetRouter encode A B h k g)
      (sheetRouter encode A B h (k+1) g) := by
  refine ⟨⟨k,hk⟩,hgate,?_⟩
  intro i hi
  have hiv : i.val ≠ k := fun hv => hi (Fin.ext hv)
  simpa only [sheetRouter, Equiv.trans_apply, Equiv.apply_symm_apply] using
    (router_succ_k_eq_away A B h k (encode g) i hiv).symm

/-- A horizontal unit coordinate change is exactly a valid quotient gluing
at the crossed wall, whenever a sheet digit changes. -/
theorem coordinateRouter_unit_x_compatible_at {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (X Y V : ℕ) (g : H) :
    SheetCompatible S.ratios encode (coordinateSheetRouter S encode A B X Y g)
      (coordinateSheetRouter S encode A B (X+1) Y g) ((X+1)/2) V := by
  by_cases hchange : completedStages S X = completedStages S (X+1)
  · simp only [coordinateSheetRouter, hchange]
    exact sheetCompatible_refl _ _ _ _ _
  · obtain ⟨i,hindex,hstage⟩ := completedStages_change_at_stage S X hchange
    have hbound : completedStages S X < S.ratios.length := by have := i.isLt; omega
    have hmono := completedStages_mono S (Nat.le_succ X)
    simp only [Nat.succ_eq_add_one] at hmono
    have hunit := completedStages_unit_step S X
    have hcount : completedStages S (X+1) = completedStages S X+1 := by omega
    have hidx : i = ⟨completedStages S X,hbound⟩ := Fin.ext hindex
    have hgate : GateAt S.ratios ⟨completedStages S X,hbound⟩ ((X+1)/2) := by
      rw [← hidx]
      have heq : (X+1)/2 = stageCoordinate S.ratios (i.val+1) := by omega
      rw [heq]
      exact stageCoordinate_gate S i
    simp only [coordinateSheetRouter, hcount]
    exact licensedSheetStep_compatible (sheetRouter_succ_h_licensed encode A B
      (completedStages S X) (completedStages S Y) ((X+1)/2) V hbound (Or.inl hgate) g)

/-- Vertical unit coordinate changes satisfy the same actual quotient rule. -/
theorem coordinateRouter_unit_y_compatible_at {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (X Y U : ℕ) (g : H) :
    SheetCompatible S.ratios encode (coordinateSheetRouter S encode A B X Y g)
      (coordinateSheetRouter S encode A B X (Y+1) g) U ((Y+1)/2) := by
  by_cases hchange : completedStages S Y = completedStages S (Y+1)
  · simp only [coordinateSheetRouter, hchange]
    exact sheetCompatible_refl _ _ _ _ _
  · obtain ⟨i,hindex,hstage⟩ := completedStages_change_at_stage S Y hchange
    have hbound : completedStages S Y < S.ratios.length := by have := i.isLt; omega
    have hmono := completedStages_mono S (Nat.le_succ Y)
    simp only [Nat.succ_eq_add_one] at hmono
    have hunit := completedStages_unit_step S Y
    have hcount : completedStages S (Y+1) = completedStages S Y+1 := by omega
    have hidx : i = ⟨completedStages S Y,hbound⟩ := Fin.ext hindex
    have hgate : GateAt S.ratios ⟨completedStages S Y,hbound⟩ ((Y+1)/2) := by
      rw [← hidx]
      have heq : (Y+1)/2 = stageCoordinate S.ratios (i.val+1) := by omega
      rw [heq]
      exact stageCoordinate_gate S i
    simp only [coordinateSheetRouter, hcount]
    exact licensedSheetStep_compatible (sheetRouter_succ_k_licensed encode A B
      (completedStages S X) (completedStages S Y) U ((Y+1)/2) hbound (Or.inr hgate) g)

/-- The original unit-step statement with its natural other coordinate. -/
theorem coordinateRouter_unit_x_compatible {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (X Y : ℕ) (g : H) :
    SheetCompatible S.ratios encode (coordinateSheetRouter S encode A B X Y g)
      (coordinateSheetRouter S encode A B (X+1) Y g) ((X+1)/2) (Y/2) :=
  coordinateRouter_unit_x_compatible_at S encode A B X Y (Y/2) g

theorem coordinateRouter_unit_y_compatible {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (X Y : ℕ) (g : H) :
    SheetCompatible S.ratios encode (coordinateSheetRouter S encode A B X Y g)
      (coordinateSheetRouter S encode A B X (Y+1) g) (X/2) ((Y+1)/2) :=
  coordinateRouter_unit_y_compatible_at S encode A B X Y (X/2) g

/-- A routed odd-odd cell center has exactly the same quotient corner as the
routed geometric corner, for every one of its four actual cell corners. -/
theorem coordinateRouter_center_corner_compatible {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (c : Cell H S.length)
    (X Y : ℕ) (hcorner : CornerOf c X Y) :
    SheetCompatible S.ratios encode
      (coordinateSheetRouter S encode A B (2*c.x.val+1) (2*c.y.val+1) c.sheet)
      (coordinateSheetRouter S encode A B (2*X) (2*Y) c.sheet) X Y := by
  have hx : SheetCompatible S.ratios encode
      (coordinateSheetRouter S encode A B (2*c.x.val+1) (2*c.y.val+1) c.sheet)
      (coordinateSheetRouter S encode A B (2*X) (2*c.y.val+1) c.sheet) X Y := by
    by_cases he : X = c.x.val
    · subst X
      simp only [coordinateSheetRouter, ← completedStages_even_odd]
      exact sheetCompatible_refl _ _ _ _ _
    · have hr : X = c.x.val+1 := by rcases hcorner with ⟨h1,h2,h3,h4⟩; omega
      have h := coordinateRouter_unit_x_compatible_at S encode A B
        (2*c.x.val+1) (2*c.y.val+1) Y c.sheet
      have hdouble : 2*c.x.val+1+1 = 2*X := by omega
      have hdiv : (2*c.x.val+1+1)/2 = X := by omega
      rw [hdiv,hdouble] at h
      exact h
  have hy : SheetCompatible S.ratios encode
      (coordinateSheetRouter S encode A B (2*X) (2*c.y.val+1) c.sheet)
      (coordinateSheetRouter S encode A B (2*X) (2*Y) c.sheet) X Y := by
    by_cases he : Y = c.y.val
    · subst Y
      simp only [coordinateSheetRouter, ← completedStages_even_odd]
      exact sheetCompatible_refl _ _ _ _ _
    · have hr : Y = c.y.val+1 := by rcases hcorner with ⟨h1,h2,h3,h4⟩; omega
      have h := coordinateRouter_unit_y_compatible_at S encode A B
        (2*X) (2*c.y.val+1) X c.sheet
      have hdouble : 2*c.y.val+1+1 = 2*Y := by omega
      have hdiv : (2*c.y.val+1+1)/2 = Y := by omega
      rw [hdiv,hdouble] at h
      exact h
  exact sheetCompatible_trans hx hy
/-- Shared top/bottom face boundaries agree as original sheet labels. -/
theorem coordinateRouter_top_boundary {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (X : ℕ) (g : H) :
    coordinateSheetRouter S encode A B X (2*S.length) g =
      coordinateSheetRouter S encode A B X 0 (encode.symm (B.perm (encode g))) := by
  apply encode.injective
  simp only [coordinateSheetRouter, completedStages_full, completedStages_zero,
    sheetRouter, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact router_top_boundary A B (completedStages S X) (encode g)

/-- Shared right/left face boundaries agree for commuting original actions. -/
theorem coordinateRouter_right_boundary {H : Type*} {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (A B : PrefixPermutation b S.ratios.length) (hcomm : Function.Commute A.perm B.perm)
    (Y : ℕ) (g : H) :
    coordinateSheetRouter S encode A B (2*S.length) Y g =
      coordinateSheetRouter S encode A B 0 Y (encode.symm (A.perm (encode g))) := by
  apply encode.injective
  simp only [coordinateSheetRouter, completedStages_full, completedStages_zero,
    sheetRouter, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact router_right_boundary A B hcomm (completedStages S Y) (encode g)

end FractionalDimension.CarrierRouter

#print axioms FractionalDimension.CarrierRouter.completedStages_full
#print axioms FractionalDimension.CarrierRouter.completedStages_even_odd
#print axioms FractionalDimension.CarrierRouter.coordinateRouter_unit_x_compatible
#print axioms FractionalDimension.CarrierRouter.coordinateRouter_unit_y_compatible
#print axioms FractionalDimension.CarrierRouter.coordinateRouter_top_boundary
#print axioms FractionalDimension.CarrierRouter.coordinateRouter_right_boundary
#print axioms FractionalDimension.CarrierRouter.coordinateRouter_center_corner_compatible
