import CarrierUnitMesh.BalancedUnitGeometry

/-! SOURCE ONLY. Finite indexing is an exact graph isomorphism of the actual
unit graphs. The all-real cover follows from their proved integer ball counts,
with lower counts needed only through their actual diameter. This does not
identify either unit metric with the cell-intersection or physical-star metric. -/
namespace FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge
open CarrierGeometry
noncomputable section
universe u
set_option maxHeartbeats 2400000

/-- An exact finite indexing, preserving the graph rather than changing edges. -/
def unitIndexedGraph {V : Type u} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl

def unitIndexedIso {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G ≃g unitIndexedGraph G := G.overFinIso rfl

theorem unitIndexedIso_dist {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (v w : V) :
    (unitIndexedGraph G).dist (unitIndexedIso G v) (unitIndexedIso G w) = G.dist v w := by
  apply MetricTransport.dist_eq_of_equiv (unitIndexedIso G).toEquiv
  · intro x y
    exact (unitIndexedIso G).map_rel_iff.symm
  · exact hG
  · exact (unitIndexedIso G).connected_iff.mp hG

/-- Exact finite reindexing of every integer ball, including radius zero. -/
theorem unitIndexedGraph_ball_card {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (v : Fin (Fintype.card V)) (rad : ℕ) :
    (AssouadSeparatorProof.ball (unitIndexedGraph G) v rad).card =
      (CliqueBlowupSpheres.ball G ((unitIndexedIso G).symm v) rad).card := by
  classical
  let e := unitIndexedIso G
  apply Finset.card_bij (fun w _ => e.symm w)
  · intro w hw
    apply (CliqueBlowupSpheres.mem_ball _ _ _ _).mpr
    have hd := unitIndexedIso_dist G hG (e.symm v) (e.symm w)
    have hm := (AssouadSeparatorProof.mem_ball _ _ _ _).mp hw
    simp only [e, RelIso.apply_symm_apply] at hd
    exact hd.symm.trans_le hm
  · intro w hw z hz heq
    exact e.symm.injective heq
  · intro w hw
    refine ⟨e w, ?_, ?_⟩
    · apply (AssouadSeparatorProof.mem_ball _ _ _ _).mpr
      have hd := unitIndexedIso_dist G hG (e.symm v) w
      have hm := (CliqueBlowupSpheres.mem_ball _ _ _ _).mp hw
      simpa only [e, RelIso.apply_symm_apply] using hd.trans_le hm
    · exact e.symm_apply_apply w

/-- Internal transport helper. The actual balanced applications below discharge
all ball and connectedness arguments, rather than accepting certificates. -/
theorem unitIndexed_uniformCover_of_counts {V : ℕ → Type u} [∀ m, Fintype (V m)]
    (G : (m : ℕ) → SimpleGraph (V m)) {s c C : ℝ}
    (hs : 0 ≤ s) (hc : 0 < c) (hC : 0 < C)
    (hconn : ∀ m, (G m).Connected)
    (hlower : ∀ m (v : V m) (rad : ℕ), 1 ≤ rad → rad ≤ (G m).diam →
      c*(rad:ℝ)^s ≤ ((CliqueBlowupSpheres.ball (G m) v rad).card:ℝ))
    (hupper : ∀ m (v : V m) (rad : ℕ), 1 ≤ rad →
      ((CliqueBlowupSpheres.ball (G m) v rad).card:ℝ) ≤ C*(rad:ℝ)^s) :
    UniformCover (fun m => Fintype.card (V m)) (fun m => unitIndexedGraph (G m)) s := by
  apply AhlforsCovering.uniformCover_of_nat_ball_counts hs hc hC
    (fun m => (unitIndexedIso (G m)).connected_iff.mp (hconn m)) (fun m => (G m).diam)
  · intro m v w
    haveI : Nonempty (V m) := (hconn m).nonempty
    have hfinite : (G m).ediam ≠ ⊤ := ((G m).connected_iff_ediam_ne_top).mp (hconn m)
    have hd := unitIndexedIso_dist (G m) (hconn m)
      ((unitIndexedIso (G m)).symm v) ((unitIndexedIso (G m)).symm w)
    simpa only [RelIso.apply_symm_apply] using hd.trans_le ((G m).dist_le_diam hfinite)
  · intro m v rad hrad hrD
    rw [unitIndexedGraph_ball_card (G m) (hconn m)]
    exact hlower m _ rad hrad hrD
  · intro m v rad hrad
    rw [unitIndexedGraph_ball_card (G m) (hconn m)]
    exact hupper m _ rad hrad

/-- All enumeration data are derived from the actual sheet encoding. -/
def refinedFiniteSize {H : Type u} {b : ℕ} (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) : ℕ := by
  letI : Fintype (RefinedVertex S.ratios e) := refinedVertexFintype e
  exact Fintype.card (RefinedVertex S.ratios e)

def refinedFiniteGraph {H : Type u} {b : ℕ} (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) : SimpleGraph (Fin (refinedFiniteSize S e)) := by
  letI : Fintype (RefinedVertex S.ratios e) := refinedVertexFintype e
  exact unitIndexedGraph (refinedUnitGraph S.ratios e)

def coarseFiniteSize {H : Type u} {b : ℕ} (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) : ℕ := by
  letI : Fintype (CarrierVertex S.ratios e) := coarseVertexFintype e
  exact Fintype.card (CarrierVertex S.ratios e)

def coarseFiniteGraph {H : Type u} {b : ℕ} (S : SubdivisionData)
    (e : H ≃ DigitWord b S.ratios.length) : SimpleGraph (Fin (coarseFiniteSize S e)) := by
  letI : Fintype (CarrierVertex S.ratios e) := coarseVertexFintype e
  exact unitIndexedGraph (coarseUnitGraph S.ratios e)

/-- Actual coarse/refined balanced unit graphs satisfy the all-real-radius cover.
The same fixed numeric recipe and encoding are retained. No finite/nonempty,
ball-growth, diameter, covering, degree, code, or spectral premise is an input. -/
theorem balanced_unit_uniformCover {H : ℕ → Type u} {lo hi b : ℕ} {theta alpha : ℝ}
    (hlo : 3 ≤ lo) (horder : lo ≤ hi) (hlodd : Odd lo) (hhodd : Odd hi)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (ha : 0 ≤ alpha) (hb : 1 ≤ b)
    (hgrowth : BalancedScales.growth lo hi theta ^ alpha = (b:ℝ))
    (encode : ∀ m, H m ≃ DigitWord b (balancedRatios lo hi theta m).length) :
    let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
    UniformCover (fun m => refinedFiniteSize (S m) (encode m))
      (fun m => refinedFiniteGraph (S m) (encode m)) (alpha+2) ∧
    UniformCover (fun m => coarseFiniteSize (S m) (encode m))
      (fun m => coarseFiniteGraph (S m) (encode m)) (alpha+2) := by
  let S := fun m => balancedSubdivision lo hi theta m hlo (hlo.trans horder) hlodd hhodd
  change UniformCover (fun m => refinedFiniteSize (S m) (encode m))
    (fun m => refinedFiniteGraph (S m) (encode m)) (alpha+2) ∧
    UniformCover (fun m => coarseFiniteSize (S m) (encode m))
    (fun m => coarseFiniteGraph (S m) (encode m)) (alpha+2)
  obtain ⟨cf,Cf,ck,Ck,hcf,hCf,hck,hCk,hgeom⟩ :=
    balanced_unit_graph_geometry hlo horder hlodd hhodd ht0 ht1 ha hb hgrowth
  have hgeom' (m : ℕ) := hgeom m (encode m)
  constructor
  · letI : ∀ m, Fintype (RefinedVertex (S m).ratios (encode m)) :=
      fun m => refinedVertexFintype (encode m)
    have hball (m : ℕ) (v : RefinedVertex (S m).ratios (encode m)) (rad : ℕ) :
        refinedBall (S m) (encode m) v rad =
          CliqueBlowupSpheres.ball (refinedUnitGraph (S m).ratios (encode m)) v rad := by
      ext w
      exact (_root_.FractionalDimension.CarrierUnitMesh.mem_refinedBall
        (S m) (encode m) v w rad).trans
        (_root_.FractionalDimension.CliqueBlowupSpheres.mem_ball
          (refinedUnitGraph (S m).ratios (encode m)) v w rad).symm
    change UniformCover (fun m => Fintype.card (RefinedVertex (S m).ratios (encode m)))
      (fun m => unitIndexedGraph (refinedUnitGraph (S m).ratios (encode m))) (alpha+2)
    apply unitIndexed_uniformCover_of_counts
      (fun m => refinedUnitGraph (S m).ratios (encode m)) (by linarith) hcf hCf
      (fun m => (hgeom' m).1.1)
    · intro m v rad hrad hrD
      have h := ((hgeom' m).2.2.1 v rad).2 hrD
      rw [hball] at h
      simpa only [Nat.max_eq_right hrad] using h
    · intro m v rad hrad
      have h := ((hgeom' m).2.2.1 v rad).1
      rw [hball] at h
      simpa only [Nat.max_eq_right hrad] using h
  · letI : ∀ m, Fintype (CarrierVertex (S m).ratios (encode m)) :=
      fun m => coarseVertexFintype (encode m)
    have hball (m : ℕ) (v : CarrierVertex (S m).ratios (encode m)) (rad : ℕ) :
        coarseBall (S m) (encode m) v rad =
          CliqueBlowupSpheres.ball (coarseUnitGraph (S m).ratios (encode m)) v rad := by
      ext w
      exact (_root_.FractionalDimension.CarrierUnitMesh.mem_coarseBall
        (S m) (encode m) v w rad).trans
        (_root_.FractionalDimension.CliqueBlowupSpheres.mem_ball
          (coarseUnitGraph (S m).ratios (encode m)) v w rad).symm
    change UniformCover (fun m => Fintype.card (CarrierVertex (S m).ratios (encode m)))
      (fun m => unitIndexedGraph (coarseUnitGraph (S m).ratios (encode m))) (alpha+2)
    apply unitIndexed_uniformCover_of_counts
      (fun m => coarseUnitGraph (S m).ratios (encode m)) (by linarith) hck hCk
      (fun m => (hgeom' m).2.1.1)
    · intro m v rad hrad hrD
      have h := ((hgeom' m).2.2.2 v rad).2 hrD
      rw [hball] at h
      simpa only [Nat.max_eq_right hrad] using h
    · intro m v rad hrad
      have h := ((hgeom' m).2.2.2 v rad).1
      rw [hball] at h
      simpa only [Nat.max_eq_right hrad] using h

end
end FractionalDimension.CarrierUnitMesh.GeometryFactoryBridge
