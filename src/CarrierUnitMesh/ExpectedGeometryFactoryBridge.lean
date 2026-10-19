import CarrierUnitMesh.IntegralUnitCovering

/-! Handwritten expected types. SOURCE ONLY: no compilation or axiom report has run. -/
open FractionalDimension FractionalDimension.CarrierGeometry
open FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge

example {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (v w : V) :
    (unitIndexedGraph G).dist (unitIndexedIso G v) (unitIndexedIso G w) = G.dist v w :=
  unitIndexedIso_dist G hG v w

example {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (v : Fin (Fintype.card V)) :
    (FractionalDimension.AssouadSeparatorProof.ball (unitIndexedGraph G) v 0).card =
      (FractionalDimension.CliqueBlowupSpheres.ball G ((unitIndexedIso G).symm v) 0).card :=
  unitIndexedGraph_ball_card G hG v 0

example (ell lo hi : ℕ) (theta alpha : ℝ)
    (hlo : 3 ≤ lo) (ho : lo ≤ hi) (hl : Odd lo) (hh : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha)
    (hg : FractionalDimension.BalancedScales.growth lo hi theta ^ alpha =
      (FractionalDimension.CongruenceDigits.branching ell:ℝ)) :
    let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans ho) hl hh
    UniformCover (fun m => integralRefinedSize ell (S m))
      (fun m => integralRefinedGraph ell (S m)) (alpha+2) ∧
    UniformCover (fun m => integralCoarseSize ell (S m))
      (fun m => integralCoarseGraph ell (S m)) (alpha+2) :=
  integral_balanced_unit_uniformCover ell hlo ho hl hh ht0 ht1 ha hg

example (ell lo hi : ℕ) (theta beta : ℝ)
    (hbeta : 2 < beta) (hlo : 3 ≤ lo) (ho : lo ≤ hi) (hl : Odd lo) (hh : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (hg : FractionalDimension.BalancedScales.growth lo hi theta ^ (beta-2) =
      (FractionalDimension.CongruenceDigits.branching ell:ℝ)) :
    let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans ho) hl hh
    AssouadDim (fun m => integralRefinedSize ell (S m))
      (fun m => integralRefinedGraph ell (S m)) ≤ (beta:EReal) ∧
    AssouadDim (fun m => integralCoarseSize ell (S m))
      (fun m => integralCoarseGraph ell (S m)) ≤ (beta:EReal) := by
  have h := integral_balanced_unit_assouad_le ell hlo ho hl hh ht0 ht1
    (by linarith : 0 ≤ beta-2) hg
  simpa only [sub_add_cancel] using h

#print axioms FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge.unitIndexedIso_dist
#print axioms FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge.unitIndexedGraph_ball_card
#print axioms FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge.unitIndexed_uniformCover_of_counts
#print axioms FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge.balanced_unit_uniformCover
#print axioms FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge.integral_balanced_unit_uniformCover
#print axioms FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge.integral_balanced_unit_assouad_le
