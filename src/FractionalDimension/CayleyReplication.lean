import FractionalDimension.GKAdjoint

namespace FractionalDimension.GKDistance
open scoped BigOperators
variable {G I J : Type*}

def repeatOccurrences (q : ℕ) (a : I→G) : Fin q×I→G := fun i => a i.2

def repeatInverse (q : ℕ) (invI : I≃I) : (Fin q×I)≃(Fin q×I) :=
  Equiv.prodCongr (Equiv.refl _) invI

section Operators
variable [Group G] [Fintype G] [Fintype I] [Fintype J]

omit [Fintype G] in
theorem leftAdj_repeatOccurrences (q : ℕ) (a : I→G) (f : G→ℝ) (g : G) :
    leftAdj (repeatOccurrences q a) f g=(q : ℝ)*leftAdj a f g := by
  simp [leftAdj,repeatOccurrences,Fintype.sum_prod_type]

omit [Fintype G] in
theorem rightAdj_repeatOccurrences (q : ℕ) (b : J→G) (f : G→ℝ) (g : G) :
    rightAdj (repeatOccurrences q b) f g=(q : ℝ)*rightAdj b f g := by
  simp [rightAdj,repeatOccurrences,Fintype.sum_prod_type]

omit [Group G] [Fintype I] [Fintype J] in
theorem energy_const_mul (c : ℝ) (f : G→ℝ) :
    energy (fun g => c*f g)=c^2*energy f := by
  simp [energy,mul_pow,Finset.mul_sum]

omit [Group G] [Fintype I] [Fintype J] in
theorem spectralBound_const_mul (T : (G→ℝ)→G→ℝ) (lam c : ℝ)
    (hc : 0≤c) (h : SpectralBound T lam) :
    SpectralBound (fun f g => c*T f g) (c*lam) := by
  refine ⟨mul_nonneg hc h.1,?_⟩
  intro f hf
  rw [energy_const_mul]
  calc
    c^2*energy (T f) ≤ c^2*(lam^2*energy f) :=
      mul_le_mul_of_nonneg_left (h.2 f hf) (sq_nonneg c)
    _ = (c*lam)^2*energy f := by ring

omit [Fintype J] in
theorem leftAdj_repeat_spectral (q : ℕ) (a : I→G) (lam : ℝ)
    (h : SpectralBound (leftAdj a) lam) :
    SpectralBound (leftAdj (repeatOccurrences q a)) ((q : ℝ)*lam) := by
  have he : leftAdj (repeatOccurrences q a) =
      fun f g => (q : ℝ)*leftAdj a f g := by
    funext f g
    exact leftAdj_repeatOccurrences q a f g
  rw [he]
  exact spectralBound_const_mul _ _ _ (Nat.cast_nonneg q) h

omit [Fintype I] in
theorem rightAdj_repeat_spectral (q : ℕ) (b : J→G) (lam : ℝ)
    (h : SpectralBound (rightAdj b) lam) :
    SpectralBound (rightAdj (repeatOccurrences q b)) ((q : ℝ)*lam) := by
  have he : rightAdj (repeatOccurrences q b) =
      fun f g => (q : ℝ)*rightAdj b f g := by
    funext f g
    exact rightAdj_repeatOccurrences q b f g
  rw [he]
  exact spectralBound_const_mul _ _ _ (Nat.cast_nonneg q) h

variable [DecidableEq G]

omit [DecidableEq G] in
/-- Repetition preserves every occurrence, inverse pairing and actual operator,
with exactly scaled degree and spectral constants. -/
theorem cayleyExpansion_repeat (q : ℕ) (a : I→G) (b : J→G)
    (invI : I≃I) (invJ : J≃J) (Delta : ℕ) (la lb : ℝ)
    (C : CayleyExpansionInputs a b invI invJ Delta la lb) :
    CayleyExpansionInputs (repeatOccurrences q a) (repeatOccurrences q b)
      (repeatInverse q invI) (repeatInverse q invJ) (q*Delta)
      ((q : ℝ)*la) ((q : ℝ)*lb) where
  cardA := by simp only [Fintype.card_prod,Fintype.card_fin,C.cardA]
  cardB := by simp only [Fintype.card_prod,Fintype.card_fin,C.cardB]
  inverseA := fun i => C.inverseA i.2
  inverseB := fun j => C.inverseB j.2
  involutionA := fun i => Prod.ext rfl (C.involutionA i.2)
  involutionB := fun j => Prod.ext rfl (C.involutionB j.2)
  spectralA := leftAdj_repeat_spectral q a la C.spectralA
  spectralB := rightAdj_repeat_spectral q b lb C.spectralB

end Operators

/-- The genuine repeated operator has explicit K slack at its repeated degree. -/
theorem repeated_spectral_slack (q Delta : ℕ) (lam K : ℝ)
    (h : lam^2≤4*K*(Delta : ℝ)) :
    ((q : ℝ)*lam)^2 ≤ 4*((q : ℝ)*K)*(q*Delta : ℕ) := by
  push_cast
  calc
    ((q : ℝ)*lam)^2=(q : ℝ)^2*lam^2 := by ring
    _ ≤ (q : ℝ)^2*(4*K*(Delta : ℝ)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem repeated_degree_1024_divisible [Fintype I] :
    1024 ∣ Fintype.card (Fin 1024×I) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact dvd_mul_right 1024 (Fintype.card I)

end FractionalDimension.GKDistance
