import FractionalDimension.AxisAffines
import FractionalDimension.CoarseWindows

open scoped BigOperators

namespace FractionalDimension.CarrierGeometry

attribute [local instance] Classical.propDecidable

noncomputable def allAxisAffines (s : ℕ) (E : Finset ℕ) : Finset (ℤ × ℤ) :=
  E.powerset.biUnion (axisAffineCandidates s)

theorem allAxisAffines_card (s : ℕ) (E : Finset ℕ) :
    (allAxisAffines s E).card ≤ 2^E.card * 12 := by
  calc
    _ ≤ ∑ w ∈ E.powerset, (axisAffineCandidates s w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ E.powerset, 12 := Finset.sum_le_sum (fun w _ => axisAffineCandidates_card s w)
    _ = 2^E.card * 12 := by simp

theorem allAxisAffines_nonzero (s : ℕ) (E : Finset ℕ) (a : ℤ × ℤ)
    (ha : a ∈ allAxisAffines s E) : a.1 ≠ 0 := by
  obtain ⟨w, hw, ha⟩ := Finset.mem_biUnion.mp ha
  exact axisAffineCandidates_nonzero s w a ha

def combineAxisAffines (p : (ℤ×ℤ) × (ℤ×ℤ)) : FractionalDimension.SphereCounting.AxisAffines :=
  ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩

noncomputable def sphereAffineCandidates (s t : ℕ) (E F : Finset ℕ) :
    Finset FractionalDimension.SphereCounting.AxisAffines :=
  ((allAxisAffines s E).product (allAxisAffines t F)).image combineAxisAffines

theorem sphereAffineCandidates_card (s t : ℕ) (E F : Finset ℕ) :
    (sphereAffineCandidates s t E F).card ≤ (2^E.card * 12) * (2^F.card * 12) := by
  calc
    _ ≤ ((allAxisAffines s E).product (allAxisAffines t F)).card := Finset.card_image_le
    _ = (allAxisAffines s E).card * (allAxisAffines t F).card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul (allAxisAffines_card s E) (allAxisAffines_card t F)

theorem sphereAffineCandidates_nonzero (s t : ℕ) (E F : Finset ℕ)
    (a : FractionalDimension.SphereCounting.AxisAffines) (ha : a ∈ sphereAffineCandidates s t E F) :
    a.Nonzero := by
  obtain ⟨⟨ax, ay⟩, hp, rfl⟩ := Finset.mem_image.mp ha
  have hp := Finset.mem_product.mp hp
  exact ⟨allAxisAffines_nonzero s E ax hp.1, allAxisAffines_nonzero t F ay hp.2⟩

/-- A radius-r endpoint has a concrete nonzero affine level witness chosen
from a finite set fixed by the root and the coarse coordinate windows. -/
theorem sphere_endpoint_affine_witness {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (k r : ℕ)
    (hr : (cellGraph S.ratios encode).dist c d = r)
    (hcut : 128 * suffixScale S.ratios k ≤ r) :
    ∃ a ∈ sphereAffineCandidates c.x.val c.y.val
      (coarseWallWindow S.ratios c.x.val k r) (coarseWallWindow S.ratios c.y.val k r),
      a.xSlope * (d.x.val:ℤ) + a.xOffset = (r:ℤ) ∨
      a.ySlope * (d.y.val:ℤ) + a.yOffset = (r:ℤ) := by
  classical
  have heq := coarseDistance_exact_at_cutoff S encode c d k r hr hcut
  obtain ⟨P, hP⟩ := (PairPlan.coarse_optimizer S encode c d k).1
  have hPr : P.length = r := hP.trans heq
  let Q := P.coarseOnly
  have hQ : Q.length ≤ r := P.coarseOnly_length_le.trans (le_of_eq hPr)
  have hQC : Q.contract.length = r := by
    have hupper := Q.contract_length_le.trans hQ
    have hlower := (PairPlan.coarse_optimizer S encode c d k).2 Q.contract
    omega
  have hX : Q.X.walls ⊆ coarseWallWindow S.ratios c.x.val k r :=
    P.X.coarseOnly_window S.ratios k ((Nat.le_max_left _ _).trans (le_of_eq hPr))
  have hY : Q.Y.walls ⊆ coarseWallWindow S.ratios c.y.val k r :=
    P.Y.coarseOnly_window S.ratios k ((Nat.le_max_right _ _).trans (le_of_eq hPr))
  obtain ⟨ax, hax, heX⟩ := Q.X.contract_affine
  obtain ⟨ay, hay, heY⟩ := Q.Y.contract_affine
  have hax' : ax ∈ allAxisAffines c.x.val (coarseWallWindow S.ratios c.x.val k r) :=
    Finset.mem_biUnion.mpr ⟨Q.X.walls, Finset.mem_powerset.mpr hX, hax⟩
  have hay' : ay ∈ allAxisAffines c.y.val (coarseWallWindow S.ratios c.y.val k r) :=
    Finset.mem_biUnion.mpr ⟨Q.Y.walls, Finset.mem_powerset.mpr hY, hay⟩
  refine ⟨combineAxisAffines (ax,ay), Finset.mem_image.mpr ⟨(ax,ay),
    Finset.mem_product.mpr ⟨hax', hay'⟩, rfl⟩, ?_⟩
  have hor : Q.X.contract.length = r ∨ Q.Y.contract.length = r := by
    change max Q.X.contract.length Q.Y.contract.length = r at hQC
    omega
  rcases hor with h | h
  · left; simpa only [combineAxisAffines, h] using heX
  · right; simpa only [combineAxisAffines, h] using heY

/-- The coordinate box used in the counting theorem follows from the actual
metric, not from a separate geometric assumption. -/
theorem sphere_endpoint_coordinate_window {H : Type*} {b : ℕ} (S : SubdivisionData)
    (encode : H ≃ DigitWord b S.ratios.length) (c d : Cell H S.length) (r : ℕ)
    (hr : (cellGraph S.ratios encode).dist c d = r) :
    ((d.x.val:ℤ), (d.y.val:ℤ)) ∈
      (Finset.Icc ((c.x.val:ℤ)-(r:ℤ)) ((c.x.val:ℤ)+(r:ℤ))).product
      (Finset.Icc ((c.y.val:ℤ)-(r:ℤ)) ((c.y.val:ℤ)+(r:ℤ))) := by
  have hb := reachable_distance_coordinate_bound (cellGraph_preconnected S encode c d)
  rw [hr] at hb
  unfold CoordinateBound at hb
  apply Finset.mem_product.mpr
  constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;> omega

end FractionalDimension.CarrierGeometry
