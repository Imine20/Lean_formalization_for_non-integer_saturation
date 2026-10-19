import FractionalDimension.StarOccurrence
import CarrierUnitMesh.CellDiameter

/-! Handwritten literal types for original raw generator occurrences and J. -/
namespace ExactGraphSupplementExpected
open FractionalDimension

example {n : ℕ} {C : BinaryStabilizer n} {V : Type*}
    (P : GeneratingPresentation C) (center : Fin P.generatorCount → V) (A B : ℕ)
    (hcenter : ∀ v, Nat.card {i : Fin P.generatorCount // center i = v} ≤ A)
    (hbase : ∀ q : Fin n,
      Nat.card {i : Fin P.generatorCount // nonidentityAt (P.generator i) q} ≤ B)
    (q : Fin n) :
    Nat.card {j : Fin (P.starCompletion center).generatorCount //
      nonidentityAt ((P.starCompletion center).generator j) q} ≤ B + 2*A*B :=
  GeneratingPresentation.starCompletion_occurrence_card_le P center A B hcenter hbase q

example {H : Type*} {b : ℕ} (S : CarrierGeometry.SubdivisionData)
    (e : H ≃ CarrierGeometry.DigitWord b S.ratios.length)
    (c d : CarrierGeometry.Cell H S.length) :
    (CarrierGeometry.cellGraph S.ratios e).dist c d ≤ 2*S.length :=
  CarrierGeometry.actual_distance_le_two_side S e c d

example {H : Type*} {b : ℕ} (S : CarrierGeometry.SubdivisionData)
    (e : H ≃ CarrierGeometry.DigitWord b S.ratios.length) :
    (CarrierGeometry.cellGraph S.ratios e).diam ≤ 2*S.length :=
  CarrierGeometry.actual_diameter_le_two_side S e

#print axioms GeneratingPresentation.ofFinite_occurrence_card
#print axioms GeneratingPresentation.starGenerator_occurrence_card_le
#print axioms GeneratingPresentation.starCompletion_occurrence_card_le
#print axioms CarrierGeometry.actual_distance_le_two_side
#print axioms CarrierGeometry.actual_diameter_le_two_side

end ExactGraphSupplementExpected
