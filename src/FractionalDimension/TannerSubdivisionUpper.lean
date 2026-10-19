import LLWHCloud_DistanceUpper
import FractionalDimension.KPConstructionRows
import FractionalDimension.TannerMinimalBasisLinks

/-! Actual physical logical upper witness for the genuinely constructed local
pair. Logical nonvacuity follows from its proved positive encoded dimension. -/
set_option maxHeartbeats 800000

namespace FractionalDimension.KPConstructionRows
open TannerSubdivision Subdivision DistanceUpper
open scoped Classical
variable {d : ℕ} (W : Witness d)
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The constructed witness has an actual ordinary physical logical of weight
at most (393216*d^2+1)*L times the seed qubit count. No logical-existence or
upper-distance certificate is assumed. -/
theorem Witness.physical_upper_witness
    (a b : Fin (1024*d) → G) (invI invJ : Fin (1024*d)≃Fin (1024*d))
    (L : ℕ) (hodd : L % 2 = 1) :
    ∃ p : Pauli (Fintype.card (QSite (W.rows.squares a b invI invJ) L)),
      (subdividedCode a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
        W.rows.orthogonal_A W.rows.orthogonal_B L hodd).Logical p ∧
      pauliWeight p ≤ (393216*d^2+1)*L*Fintype.card (TannerSeed.Face G (Fin (1024*d)) (Fin (1024*d))) := by
  have hseed : (TannerSeed.code a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B).HasLogical := by
    apply BinaryStabilizer.hasLogical_of_encodedQubits_pos
    have hd : 0 < d := by have := W.positive; omega
    have hlo := (W.seed_encodedQubits_bounds a b invI invJ).1
    exact (Nat.mul_pos Fintype.card_pos (by positivity : 0 < (512*d)^2)).trans_le hlo
  obtain ⟨p,hp,hwt⟩ := actual_physical_upper_witness a b invI invJ
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B L hodd hseed
  refine ⟨p,hp,?_⟩
  have hD : max
      (2 * Fintype.card (Fin (Module.finrank F2 W.CA)) * Fintype.card (Fin (Module.finrank F2 W.CB)))
      (2 * Fintype.card (Fin (Module.finrank F2 (GKDistance.binaryDual W.CA))) *
        Fintype.card (Fin (Module.finrank F2 (GKDistance.binaryDual W.CB)))) = 393216*d^2 := by
    simp only [Fintype.card_fin,W.dimension_A,W.dimension_B,W.dual_dimension_A,W.dual_dimension_B]
    have h1 : 2*(256*d)*(768*d)=393216*d^2 := by ring
    have h2 : 2*(768*d)*(256*d)=393216*d^2 := by ring
    rw [h1,h2,max_self]
  rw [hD] at hwt
  exact hwt.trans (Nat.mul_le_mul_right _ (upper_coefficient_le L (393216*d^2) hodd))

end FractionalDimension.KPConstructionRows
