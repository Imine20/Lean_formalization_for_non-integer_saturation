import FractionalDimension.GKDirectionsIncidence
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

def directionsC10 (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) := view10 a p (flatten11 a b p q d.c11)
def directionsR10 (a : I → G) (p : I ≃ I) (d : GlobalData G I J) :=
  view10 a p (flatten00 d.r00)
def directionsC01 (b : J → G) (q : J ≃ J) (d : GlobalData G I J) :=
  view01 b q (flatten00 d.c00)
def directionsR01 (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) := view01 b q (flatten11 a b p q d.r11)

/-- The complete 01 local exceptional set pays for actual 00 source columns. -/
theorem directions_column_budget00_01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := d.c00
    let r := d.r00
    let ct := directionsC01 b q d
    let rt := directionsR01 a b p q d
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsColumnTargets (fun h j => h * (b (q.symm j))⁻¹) q.symm c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_column_incidence (fun j => Equiv.mulRight (b (q.symm j))⁻¹) q.symm c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 00 local exceptional set pays for actual 01 source columns. -/
theorem directions_column_budget01_00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := directionsC01 b q d
    let r := directionsR01 a b p q d
    let ct := d.c00
    let rt := d.r00
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsColumnTargets (fun h j => h * b j) q c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_column_incidence (fun j => Equiv.mulRight (b j)) q c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 11 local exceptional set pays for actual 10 source columns. -/
theorem directions_column_budget10_11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := directionsC10 a b p q d
    let r := directionsR10 a p d
    let ct := d.c11
    let rt := d.r11
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsColumnTargets (fun h j => h * (b (q.symm j))⁻¹) q.symm c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_column_incidence (fun j => Equiv.mulRight (b (q.symm j))⁻¹) q.symm c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 10 local exceptional set pays for actual 11 source columns. -/
theorem directions_column_budget11_10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := d.c11
    let r := d.r11
    let ct := directionsC10 a b p q d
    let rt := directionsR10 a p d
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroRows (r g) : ℝ) ≤ rho * Delta / 2 then nonzeroCols (c g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsColumnTargets (fun h j => h * b j) q c r rho Delta).card +
      Fintype.card J * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_column_incidence (fun j => Equiv.mulRight (b j)) q c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 10 local exceptional set pays for actual 00 source rows. -/
theorem directions_row_budget00_10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := d.c00
    let r := d.r00
    let ct := directionsC10 a b p q d
    let rt := directionsR10 a p d
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsRowTargets (fun h i => (a (p.symm i))⁻¹ * h) p.symm c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_row_incidence (fun i => Equiv.mulLeft (a (p.symm i))⁻¹) p.symm c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 00 local exceptional set pays for actual 10 source rows. -/
theorem directions_row_budget10_00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := directionsC10 a b p q d
    let r := directionsR10 a p d
    let ct := d.c00
    let rt := d.r00
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsRowTargets (fun h i => a i * h) p c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_row_incidence (fun i => Equiv.mulLeft (a i)) p c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 11 local exceptional set pays for actual 01 source rows. -/
theorem directions_row_budget01_11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := directionsC01 b q d
    let r := directionsR01 a b p q d
    let ct := d.c11
    let rt := d.r11
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsRowTargets (fun h i => (a (p.symm i))⁻¹ * h) p.symm c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_row_incidence (fun i => Equiv.mulLeft (a (p.symm i))⁻¹) p.symm c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]

/-- The complete 01 local exceptional set pays for actual 11 source rows. -/
theorem directions_row_budget11_01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (d : GlobalData G I J) (rho Delta alpha : ℝ) (hα : 0 ≤ alpha * Delta) :
    let c := d.c11
    let r := d.r11
    let ct := directionsC01 b q d
    let rt := directionsR01 a b p q d
    let E := Finset.univ.filter (fun h =>
      alpha * Delta ≤ ((nonzeroCols (ct h) + nonzeroRows (rt h) : ℕ) : ℝ))
    ((∑ g, if (nonzeroCols (c g) : ℝ) ≤ rho * Delta / 2 then nonzeroRows (r g) else 0 : ℕ) : ℝ) ≤
      alpha * Delta * (directionsRowTargets (fun h i => a i * h) p c r rho Delta).card +
      Fintype.card I * (E.card : ℝ) := by
  classical
  intro c r ct rt E
  apply directions_row_incidence (fun i => Equiv.mulLeft (a i)) p c r ct rt rho Delta alpha hα
  intro h i j
  simp [c, r, ct, rt, directionsC10, directionsC01, directionsR10, directionsR01,
    view00, view01, view10, view11, flatten00, flatten11, mul_assoc]
end
end FractionalDimension.GKDistance
