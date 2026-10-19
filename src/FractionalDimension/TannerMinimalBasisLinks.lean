import FractionalDimension.KPLocalRows
import FractionalDimension.TannerSubdivisionLinkConnected
import FractionalDimension.SubdivisionActualLinkConsequences
import FractionalDimension.TannerSpokeOrientations

/-! The actual constructed minimal local basis matrices discharge every original
sorted seed-link connectivity requirement. Product expansion is unnecessary for
this algebraic connectivity result and is not assumed or inferred here. -/
namespace FractionalDimension.KPLocalRows
open Subdivision TannerSubdivision LocalCodes

/-- The two existing dual-code definitions agree on the original coordinates. -/
theorem binaryDual_eq_linkedSupport_dual {n : ℕ}
    (C : Submodule F2 (Fin n → F2)) :
    GKDistance.binaryDual C = LinkedSupport.dual C := by
  ext w
  change (∀ v ∈ C, (∑ i, v i * w i) = 0) ↔ (∀ v ∈ C, (∑ i, v i * w i) = 0)
  rfl

variable {n : ℕ} {CA CB : Submodule F2 (Fin n → F2)}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The same exact sorted squares on the genuine four constructed basis matrices. -/
noncomputable def LocalRows.squares (W : LocalRows CA CB)
    (a b : Fin n → G) (invI invJ : Fin n ≃ Fin n) :=
  exactSquares a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B

section Data
variable (W : LocalRows CA CB) (a b : Fin n → G) (invI invJ : Fin n ≃ Fin n)
local notation "C" => W.squares a b invI invJ

/-- All actual X seed-check links are connected for these constructed bases. -/
theorem LocalRows.xLink_connected (x : Bool × G × Fin (Module.finrank F2 CA) × Fin (Module.finrank F2 CB)) :
    (xLinkGraph C x).Connected := by
  apply actual_xLink_connected a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B
    CA CB W.u_span W.v_span
    (W.r_span.trans (binaryDual_eq_linkedSupport_dual CA))
    (W.z_span.trans (binaryDual_eq_linkedSupport_dual CB)) W.u_minimal W.v_minimal
    (by simpa only [← binaryDual_eq_linkedSupport_dual CA] using W.r_minimal)
    (by simpa only [← binaryDual_eq_linkedSupport_dual CB] using W.z_minimal)
    W.u_full W.v_full W.r_full W.z_full

/-- The actual face-overlap graph at each X check is genuinely connected. -/
theorem LocalRows.xFaceOverlap_connected (x : Bool × G × Fin (Module.finrank F2 CA) × Fin (Module.finrank F2 CB)) :
    (xFaceOverlapGraph C x).Connected := by
  have hc := W.xLink_connected a b invI invJ x
  obtain ⟨q⟩ := hc.nonempty
  obtain ⟨f, hf, _, _⟩ := supported_x_orientation_occurs a b invI invJ W.u W.v W.r W.z
    W.orthogonal_A W.orthogonal_B W.r_full W.z_full x q.val false q.property
  exact xFaceOverlapGraph_connected C x hc.preconnected f hf

/-- Nonconstant actual X-face gauges differ across a true original seam. -/
theorem LocalRows.xFace_unequal_gauges_share_endpoint {B : Type*}
    (x : Bool × G × Fin (Module.finrank F2 CA) × Fin (Module.finrank F2 CB))
    (gauge : {f // (C).x f = x} → B) (hne : ∃ f g, gauge f ≠ gauge g) :
    ∃ f g : {f // (C).x f = x}, gauge f ≠ gauge g ∧
      ((C).q0 f.val = (C).q0 g.val ∨ (C).q0 f.val = (C).q1 g.val ∨
       (C).q1 f.val = (C).q0 g.val ∨ (C).q1 f.val = (C).q1 g.val) :=
  Subdivision.xFace_unequal_gauges_share_endpoint C x (W.xLink_connected a b invI invJ x).preconnected gauge hne

/-- All actual Z seed-check links are connected for these constructed bases. -/
theorem LocalRows.zLink_connected (z : Bool × G × Fin (Module.finrank F2 (GKDistance.binaryDual CA)) × Fin (Module.finrank F2 (GKDistance.binaryDual CB))) :
    (zLinkGraph C z).Connected := by
  apply actual_zLink_connected a b invI invJ W.u W.v W.r W.z W.orthogonal_A W.orthogonal_B
    CA CB W.u_span W.v_span
    (W.r_span.trans (binaryDual_eq_linkedSupport_dual CA))
    (W.z_span.trans (binaryDual_eq_linkedSupport_dual CB)) W.u_minimal W.v_minimal
    (by simpa only [← binaryDual_eq_linkedSupport_dual CA] using W.r_minimal)
    (by simpa only [← binaryDual_eq_linkedSupport_dual CB] using W.z_minimal)
    W.u_full W.v_full W.r_full W.z_full

/-- The actual face-overlap graph at each Z check is genuinely connected. -/
theorem LocalRows.zFaceOverlap_connected (z : Bool × G × Fin (Module.finrank F2 (GKDistance.binaryDual CA)) × Fin (Module.finrank F2 (GKDistance.binaryDual CB))) :
    (zFaceOverlapGraph C z).Connected := by
  have hc := W.zLink_connected a b invI invJ z
  obtain ⟨q⟩ := hc.nonempty
  obtain ⟨f, _, hf, _⟩ := supported_z_orientation_occurs a b invI invJ W.u W.v W.r W.z
    W.orthogonal_A W.orthogonal_B W.u_full W.v_full z q.val false q.property
  exact zFaceOverlapGraph_connected C z hc.preconnected f hf

/-- Nonconstant actual Z-face gauges differ across a true original seam. -/
theorem LocalRows.zFace_unequal_gauges_share_endpoint {B : Type*}
    (z : Bool × G × Fin (Module.finrank F2 (GKDistance.binaryDual CA)) × Fin (Module.finrank F2 (GKDistance.binaryDual CB)))
    (gauge : {f // (C).z f = z} → B) (hne : ∃ f g, gauge f ≠ gauge g) :
    ∃ f g : {f // (C).z f = z}, gauge f ≠ gauge g ∧
      ((C).q0 f.val = (C).q0 g.val ∨ (C).q0 f.val = (C).q1 g.val ∨
       (C).q1 f.val = (C).q0 g.val ∨ (C).q1 f.val = (C).q1 g.val) :=
  Subdivision.zFace_unequal_gauges_share_endpoint C z (W.zLink_connected a b invI invJ z).preconnected gauge hne

end Data
end FractionalDimension.KPLocalRows
