import FractionalDimension.GKDirectionsClustering
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- Actual shared-column clustering from 00 to 01, with opposite active part 11. -/
theorem directions_column_clustering00_01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (leftAdj a) la)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, c h ∈ colSpace CA) (hw : ∀ h, view00 w h = c h + r h)
    (hsmall : (Fintype.card I : ℝ) * (Finset.univ.filter (fun g => view11 a b p q w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsColumnTargets (fun h j => h * (b (q.symm j))⁻¹) q.symm c r rho Delta).card : ℝ) ≤
      4 * la^2 * (Finset.univ.filter (fun g => view11 a b p q w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_column_cluster_transport a CA CB rho Delta la H hr hd hspec
    c r (view01 b q w) (view11 a b p q w) (fun h j => h * (b (q.symm j))⁻¹) q.symm p (Equiv.refl J) hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-column clustering from 01 to 00, with opposite active part 10. -/
theorem directions_column_clustering01_00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (leftAdj a) la)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, c h ∈ colSpace CA) (hw : ∀ h, view01 b q w h = c h + r h)
    (hsmall : (Fintype.card I : ℝ) * (Finset.univ.filter (fun g => view10 a p w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsColumnTargets (fun h j => h * b j) q c r rho Delta).card : ℝ) ≤
      4 * la^2 * (Finset.univ.filter (fun g => view10 a p w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_column_cluster_transport a CA CB rho Delta la H hr hd hspec
    c r (view00 w) (view10 a p w) (fun h j => h * b j) q p (Equiv.refl J) hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-column clustering from 10 to 11, with opposite active part 01. -/
theorem directions_column_clustering10_11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (leftAdj a) la)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, c h ∈ colSpace CA) (hw : ∀ h, view10 a p w h = c h + r h)
    (hsmall : (Fintype.card I : ℝ) * (Finset.univ.filter (fun g => view01 b q w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsColumnTargets (fun h j => h * (b (q.symm j))⁻¹) q.symm c r rho Delta).card : ℝ) ≤
      4 * la^2 * (Finset.univ.filter (fun g => view01 b q w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_column_cluster_transport a CA CB rho Delta la H hr hd hspec
    c r (view11 a b p q w) (view01 b q w) (fun h j => h * (b (q.symm j))⁻¹) q.symm p.symm (Equiv.refl J) hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-column clustering from 11 to 10, with opposite active part 00. -/
theorem directions_column_clustering11_10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta la : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (leftAdj a) la)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, c h ∈ colSpace CA) (hw : ∀ h, view11 a b p q w h = c h + r h)
    (hsmall : (Fintype.card I : ℝ) * (Finset.univ.filter (fun g => view00 w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsColumnTargets (fun h j => h * b j) q c r rho Delta).card : ℝ) ≤
      4 * la^2 * (Finset.univ.filter (fun g => view00 w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_column_cluster_transport a CA CB rho Delta la H hr hd hspec
    c r (view10 a p w) (view00 w) (fun h j => h * b j) q p.symm (Equiv.refl J) hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-row clustering from 00 to 10, with opposite active part 11. -/
theorem directions_row_clustering00_10
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, r h ∈ rowSpace CB) (hw : ∀ h, view00 w h = c h + r h)
    (hsmall : (Fintype.card J : ℝ) * (Finset.univ.filter (fun g => view11 a b p q w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsRowTargets (fun h i => (a (p.symm i))⁻¹ * h) p.symm c r rho Delta).card : ℝ) ≤
      4 * lb^2 * (Finset.univ.filter (fun g => view11 a b p q w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_row_cluster_transport b CA CB rho Delta lb H hr hd hspec
    c r (view10 a p w) (view11 a b p q w) (fun h i => (a (p.symm i))⁻¹ * h) p.symm (Equiv.refl I) q hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-row clustering from 10 to 00, with opposite active part 01. -/
theorem directions_row_clustering10_00
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, r h ∈ rowSpace CB) (hw : ∀ h, view10 a p w h = c h + r h)
    (hsmall : (Fintype.card J : ℝ) * (Finset.univ.filter (fun g => view01 b q w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsRowTargets (fun h i => a i * h) p c r rho Delta).card : ℝ) ≤
      4 * lb^2 * (Finset.univ.filter (fun g => view01 b q w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_row_cluster_transport b CA CB rho Delta lb H hr hd hspec
    c r (view00 w) (view01 b q w) (fun h i => a i * h) p (Equiv.refl I) q hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-row clustering from 01 to 11, with opposite active part 10. -/
theorem directions_row_clustering01_11
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, r h ∈ rowSpace CB) (hw : ∀ h, view01 b q w h = c h + r h)
    (hsmall : (Fintype.card J : ℝ) * (Finset.univ.filter (fun g => view10 a p w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsRowTargets (fun h i => (a (p.symm i))⁻¹ * h) p.symm c r rho Delta).card : ℝ) ≤
      4 * lb^2 * (Finset.univ.filter (fun g => view10 a p w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_row_cluster_transport b CA CB rho Delta lb H hr hd hspec
    c r (view11 a b p q w) (view10 a p w) (fun h i => (a (p.symm i))⁻¹ * h) p.symm (Equiv.refl I) q.symm hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall

/-- Actual shared-row clustering from 11 to 01, with opposite active part 00. -/
theorem directions_row_clustering11_01
    (a : I → G) (b : J → G) (p : I ≃ I) (q : J ≃ J)
    (hi : ∀ i, a (p i) = (a i)⁻¹) (hj : ∀ j, b (q j) = (b j)⁻¹)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (rho Delta lb : ℝ) (H : ProductExpansion CA CB rho Delta)
    (hr : 0 < rho) (hd : 0 < Delta) (hspec : SpectralBound (rightAdj b) lb)
    (w : Face G I J → F2) (c r : G → I → J → F2)
    (hc : ∀ h, r h ∈ rowSpace CB) (hw : ∀ h, view11 a b p q w h = c h + r h)
    (hsmall : (Fintype.card J : ℝ) * (Finset.univ.filter (fun g => view00 w g ≠ 0)).card /
      Fintype.card G ≤ rho * Delta / 4) :
    ((directionsRowTargets (fun h i => a i * h) p c r rho Delta).card : ℝ) ≤
      4 * lb^2 * (Finset.univ.filter (fun g => view00 w g ≠ 0)).card / (rho * Delta / 2)^2 := by
  classical
  have hai (i : I) : (a (p.symm i))⁻¹ = a i := by simpa using (hi (p.symm i)).symm
  have hbj (j : J) : (b (q.symm j))⁻¹ = b j := by simpa using (hj (q.symm j)).symm
  apply directions_row_cluster_transport b CA CB rho Delta lb H hr hd hspec
    c r (view01 b q w) (view00 w) (fun h i => a i * h) p (Equiv.refl I) q.symm hc
  · intro h i j
    rw [← hw]
    simp [view00, view01, view10, view11, mul_assoc]
  · intro h i j
    simp [view00, view01, view10, view11, hai, hbj, mul_assoc]
  · exact hsmall
end
end FractionalDimension.GKDistance
