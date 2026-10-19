import FractionalDimension.CarrierAhlfors
import FractionalDimension.AhlforsCovering
import FractionalDimension.MetricTransport
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Exact finite indexing and diameter-range ball estimates

Finite indexing is a graph isomorphism. The lower growth estimate is extended
from the side length to the already proved actual diameter bound 5*L.
-/

namespace FractionalDimension.CarrierGeometry

/-- Monotonicity extends the proved lower estimate to the genuine finite
diameter range, with one uniform factor 5^s. -/
theorem carrierBall_lower_through_diameter {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (s c : ℝ) (hs : 0 ≤ s) (hc : 0 < c)
    (hside : ∀ (v : Cell H S.length) (t : ℕ), 1 ≤ t → t ≤ S.length →
      c*(t:ℝ)^s ≤ ((carrierBall encode v t).card:ℝ))
    (v : Cell H S.length) (R : ℕ) (hR : 1 ≤ R) (hRD : R ≤ 5*S.length) :
    (c/(5:ℝ)^s)*(R:ℝ)^s ≤ ((carrierBall encode v R).card:ℝ) := by
  let t := min R S.length
  have ht : 1 ≤ t := by have := S.length_pos; dsimp [t]; omega
  have htL : t ≤ S.length := min_le_right _ _
  have htR : t ≤ R := min_le_left _ _
  have hRt : R ≤ 5*t := by dsimp [t]; omega
  have hRtr : (R:ℝ) ≤ 5*(t:ℝ) := by exact_mod_cast hRt
  have hp : (R:ℝ)^s ≤ (5:ℝ)^s*(t:ℝ)^s := by
    have hp' := Real.rpow_le_rpow (by positivity) hRtr hs
    rwa [Real.mul_rpow (by norm_num) (by positivity)] at hp'
  have h5 : 0 < (5:ℝ)^s := by positivity
  have hmono : ((carrierBall encode v t).card:ℝ) ≤ ((carrierBall encode v R).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (carrierBall_mono encode v htR)
  calc
    _ ≤ (c/(5:ℝ)^s)*((5:ℝ)^s*(t:ℝ)^s) :=
      mul_le_mul_of_nonneg_left hp (div_pos hc h5).le
    _ = c*(t:ℝ)^s := by field_simp
    _ ≤ _ := (hside v t ht htL).trans hmono

noncomputable def carrierFiniteSize (H : Type*) [Fintype H] (S : SubdivisionData) : ℕ :=
  Fintype.card (Cell H S.ratios.prod)

noncomputable def carrierFiniteGraph {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length) :
    SimpleGraph (Fin (carrierFiniteSize H S)) :=
  (cellGraph S.ratios encode).overFin rfl

noncomputable def carrierFiniteIso {H : Type*} [Fintype H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length) :
    cellGraph S.ratios encode ≃g carrierFiniteGraph S encode :=
  (cellGraph S.ratios encode).overFinIso rfl

theorem carrierFiniteGraph_connected {H : Type*} [Fintype H] [Nonempty H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length) :
    (carrierFiniteGraph S encode).Connected :=
  (carrierFiniteIso S encode).connected_iff.mp (cellGraph_connected S encode)

theorem carrierFiniteIso_dist {H : Type*} [Fintype H] [Nonempty H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (v w : Cell H S.length) :
    (carrierFiniteGraph S encode).dist (carrierFiniteIso S encode v) (carrierFiniteIso S encode w) =
      (cellGraph S.ratios encode).dist v w := by
  apply MetricTransport.dist_eq_of_equiv (carrierFiniteIso S encode).toEquiv
  · intro u z
    exact (carrierFiniteIso S encode).map_rel_iff.symm
  · exact cellGraph_connected S encode
  · exact carrierFiniteGraph_connected S encode

theorem carrierFiniteGraph_distance_le {H : Type*} [Fintype H] [Nonempty H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (v w : Fin (carrierFiniteSize H S)) :
    (carrierFiniteGraph S encode).dist v w ≤ 5*S.length := by
  have hd := carrierFiniteIso_dist S encode
    ((carrierFiniteIso S encode).symm v) ((carrierFiniteIso S encode).symm w)
  simpa only [RelIso.apply_symm_apply] using
    hd.trans_le (cellGraph_distance_le_five_side S encode _ _)

/-- Integer ball cardinality is exactly invariant under the finite relabeling. -/
theorem carrierFiniteGraph_ball_card {H : Type*} [Fintype H] [Nonempty H] {b : ℕ}
    (S : SubdivisionData) (encode : H ≃ DigitWord b S.ratios.length)
    (v : Fin (carrierFiniteSize H S)) (R : ℕ) :
    (AssouadSeparatorProof.ball (carrierFiniteGraph S encode) v R).card =
      (carrierBall encode ((carrierFiniteIso S encode).symm v) R).card := by
  classical
  let e := carrierFiniteIso S encode
  apply Finset.card_bij (fun w _ => e.symm w)
  · intro w hw
    apply (mem_carrierBall _ _ _ _).mpr
    have hd := carrierFiniteIso_dist S encode (e.symm v) (e.symm w)
    have hmem := (AssouadSeparatorProof.mem_ball _ _ _ _).mp hw
    simp only [e, RelIso.apply_symm_apply] at hd
    exact hd.symm.trans_le hmem
  · intro w hw z hz h
    exact e.symm.injective h
  · intro w hw
    refine ⟨e w, ?_, ?_⟩
    · apply (AssouadSeparatorProof.mem_ball _ _ _ _).mpr
      have hd := carrierFiniteIso_dist S encode (e.symm v) w
      have hmem := (mem_carrierBall _ _ _ _).mp hw
      simpa only [e, RelIso.apply_symm_apply] using hd.trans_le hmem
    · exact e.symm_apply_apply w

end FractionalDimension.CarrierGeometry

#print axioms FractionalDimension.CarrierGeometry.carrierBall_lower_through_diameter
#print axioms FractionalDimension.CarrierGeometry.carrierFiniteGraph_connected
#print axioms FractionalDimension.CarrierGeometry.carrierFiniteIso_dist
#print axioms FractionalDimension.CarrierGeometry.carrierFiniteGraph_distance_le
#print axioms FractionalDimension.CarrierGeometry.carrierFiniteGraph_ball_card