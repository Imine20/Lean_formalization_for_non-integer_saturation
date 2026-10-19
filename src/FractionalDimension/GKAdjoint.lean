import FractionalDimension.GKMixing
namespace FractionalDimension.GKDistance
open scoped BigOperators
section
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

/-- The honest spectral input includes the actual occurrence inverse pairings.
It makes no assumption about injectivity of the generator maps or commutativity. -/
structure CayleyExpansionInputs (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (Delta : ℕ) (la lb : ℝ) : Prop where
  cardA : Fintype.card I = Delta
  cardB : Fintype.card J = Delta
  inverseA : ∀ i, a (invI i) = (a i)⁻¹
  inverseB : ∀ j, b (invJ j) = (b j)⁻¹
  involutionA : ∀ i, invI (invI i) = i
  involutionB : ∀ j, invJ (invJ j) = j
  spectralA : SpectralBound (leftAdj a) la
  spectralB : SpectralBound (rightAdj b) lb

/-- Labelled inverse pairing makes the unnormalized left operator self-adjoint. -/
theorem leftAdj_adjoint (a : I → G) (invI : I ≃ I)
    (hi : ∀ i, a (invI i) = (a i)⁻¹) (f k : G → ℝ) :
    (∑ g, f g * leftAdj a k g) = ∑ g, leftAdj a f g * k g := by
  unfold leftAdj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : I) : (∑ g, f g * k (a i * g)) =
      ∑ g, f (a (invI i) * g) * k g := by
    calc
      _ = ∑ g, f ((a i)⁻¹ * g) * k (a i * ((a i)⁻¹ * g)) :=
        (Equiv.sum_comp (Equiv.mulLeft (a i)⁻¹) (fun g => f g * k (a i * g))).symm
      _ = _ := by simp [hi, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_mul]
  exact Equiv.sum_comp invI (fun i => f (a i * g) * k g)

/-- The right operator has the same property without exchanging left and right
multiplication, which would be invalid in a nonabelian group. -/
theorem rightAdj_adjoint (b : J → G) (invJ : J ≃ J)
    (hj : ∀ j, b (invJ j) = (b j)⁻¹) (f k : G → ℝ) :
    (∑ g, f g * rightAdj b k g) = ∑ g, rightAdj b f g * k g := by
  unfold rightAdj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j : J) : (∑ g, f g * k (g * b j)) =
      ∑ g, f (g * b (invJ j)) * k g := by
    calc
      _ = ∑ g, f (g * (b j)⁻¹) * k ((g * (b j)⁻¹) * b j) :=
        (Equiv.sum_comp (Equiv.mulRight (b j)⁻¹) (fun g => f g * k (g * b j))).symm
      _ = _ := by simp [hj, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_mul]
  exact Equiv.sum_comp invJ (fun j => f (g * b j) * k g)
end
end FractionalDimension.GKDistance
