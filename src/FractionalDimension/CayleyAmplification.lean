import FractionalDimension.GKAdjoint

namespace FractionalDimension.CongruenceExpanders
open scoped BigOperators
open GKDistance

section Operators
variable {G : Type*} [Group G] [Fintype G]

theorem energy_nonneg (f : G → ℝ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Addition bound in the exact real, unnormalized spectral interface. -/
theorem spectral_add {T U : (G → ℝ) → G → ℝ} {l r : ℝ}
    (hT : SpectralBound T l) (hU : SpectralBound U r) :
    SpectralBound (fun f g => T f g + U f g) (l + r) := by
  refine ⟨add_nonneg hT.1 hU.1, ?_⟩
  intro f hf
  have ht := hT.2 f hf
  have hu := hU.2 f hf
  have he := energy_nonneg f
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T f) (U f)
  have hp : energy (T f) * energy (U f) ≤ (l * r * energy f)^2 := by
    calc
      _ ≤ (l^2 * energy f) * (r^2 * energy f) :=
        mul_le_mul ht hu (energy_nonneg _) (mul_nonneg (sq_nonneg _) he)
      _ = _ := by ring
  have hc' : (∑ g, T f g * U f g) ≤ l * r * energy f := by
    have hpos : 0 ≤ l * r * energy f := mul_nonneg (mul_nonneg hT.1 hU.1) he
    nlinarith [hc.trans hp]
  have hid : energy (fun g => T f g + U f g) =
      energy (T f) + 2 * (∑ g, T f g * U f g) + energy (U f) := by
    simp only [energy, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hid]
  nlinarith

theorem spectral_id : SpectralBound (fun f : G → ℝ => f) 1 := by
  refine ⟨by norm_num, ?_⟩
  intro f _
  simp

/-- Composition requires zero-mean preservation, not commutativity. -/
theorem spectral_comp {T U : (G → ℝ) → G → ℝ} {l r : ℝ}
    (hT : SpectralBound T l) (hU : SpectralBound U r)
    (hUzero : ∀ f, (∑ g, f g) = 0 → (∑ g, U f g) = 0) :
    SpectralBound (fun f => T (U f)) (l * r) := by
  refine ⟨mul_nonneg hT.1 hU.1, ?_⟩
  intro f hf
  calc
    _ ≤ l^2 * energy (U f) := hT.2 _ (hUzero f hf)
    _ ≤ l^2 * (r^2 * energy f) :=
      mul_le_mul_of_nonneg_left (hU.2 f hf) (sq_nonneg _)
    _ = _ := by ring
end Operators

section Occurrences
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

/-- An inverse pairing on labels retains all multiplicities. -/
structure InverseLabels (a : I → G) where
  pairing : I ≃ I
  involutive : Function.Involutive pairing
  inverse : ∀ i, a (pairing i) = (a i)⁻¹

/-- Product labels implement composition in the correct noncommutative order. -/
def productLabels (a : I → G) (b : J → G) (p : I × J) : G := b p.2 * a p.1

theorem leftAdj_product (a : I → G) (b : J → G) (f : G → ℝ) :
    leftAdj (productLabels a b) f = leftAdj a (leftAdj b f) := by
  funext g
  simp [leftAdj, productLabels, Fintype.sum_prod_type, mul_assoc]

theorem product_spectral (a : I → G) (b : J → G) {l r : ℝ}
    (ha : SpectralBound (leftAdj a) l) (hb : SpectralBound (leftAdj b) r) :
    SpectralBound (leftAdj (productLabels a b)) (l * r) := by
  have he : leftAdj (productLabels a b) = (fun f => leftAdj a (leftAdj b f)) :=
    funext (leftAdj_product a b)
  rw [he]
  apply spectral_comp ha hb
  intro f hf
  rw [leftAdj_sum, hf, mul_zero]

/-- Add one identity occurrence, even if identity already occurred. -/
def withIdentity (a : I → G) : Option I → G
  | none => 1
  | some i => a i

def InverseLabels.withIdentity {a : I → G} (h : InverseLabels a) :
    InverseLabels (withIdentity a) where
  pairing := h.pairing.optionCongr
  involutive := by intro i; cases i <;> simp [Equiv.optionCongr, show ∀ i, h.pairing (h.pairing i) = i from h.involutive]
  inverse := by intro i; cases i <;> simp [Equiv.optionCongr, CongruenceExpanders.withIdentity, h.inverse]

theorem leftAdj_withIdentity (a : I → G) (f : G → ℝ) :
    leftAdj (withIdentity a) f = fun g => leftAdj a f g + f g := by
  funext g
  simp [leftAdj, withIdentity, Fintype.sum_option, add_comm]

theorem withIdentity_spectral (a : I → G) {l : ℝ}
    (ha : SpectralBound (leftAdj a) l) :
    SpectralBound (leftAdj (withIdentity a)) (l + 1) := by
  have he : leftAdj (withIdentity a) = (fun f g => leftAdj a f g + f g) :=
    funext (leftAdj_withIdentity a)
  rw [he]
  exact spectral_add ha spectral_id

/-- Reverse the two labels when inverting a product of occurrences. -/
def squareInverse {a : I → G} (h : InverseLabels a) :
    InverseLabels (productLabels a a) where
  pairing := (Equiv.prodComm I I).trans (h.pairing.prodCongr h.pairing)
  involutive := by intro p; rcases p with ⟨i,j⟩; simp [show ∀ i, h.pairing (h.pairing i) = i from h.involutive]
  inverse := by intro p; rcases p with ⟨i,j⟩; simp [productLabels, h.inverse]

/-- Ordinary squaring amplifies the gap but does not establish JMRW's degree trade-off. -/
theorem square_spectral (a : I → G) {l : ℝ}
    (ha : SpectralBound (leftAdj a) l) :
    SpectralBound (leftAdj (productLabels a a)) (l^2) := by
  simpa [pow_two] using product_spectral a a ha ha
end Occurrences
end FractionalDimension.CongruenceExpanders

namespace FractionalDimension.CongruenceExpanders
open scoped BigOperators
open GKDistance
section Symmetrization
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

/-- Adjoint identity for a possibly nonsymmetric occurrence list. -/
theorem inverse_adjoint (a : I → G) (f k : G → ℝ) :
    (∑ g, f g * leftAdj (fun i => (a i)⁻¹) k g) =
      ∑ g, leftAdj a f g * k g := by
  unfold leftAdj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : I) : (∑ g, f g * k ((a i)⁻¹ * g)) =
      ∑ g, f (a i * g) * k g := by
    calc
      _ = ∑ g, f (a i * g) * k ((a i)⁻¹ * (a i * g)) :=
        (Equiv.sum_comp (Equiv.mulLeft (a i)) _).symm
      _ = _ := by simp [mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

/-- Taking inverses of all occurrences preserves the two-sided singular bound.
This does not assume the original list was symmetric. -/
theorem inverse_spectral (a : I → G) {l : ℝ}
    (ha : SpectralBound (leftAdj a) l) :
    SpectralBound (leftAdj (fun i => (a i)⁻¹)) l := by
  refine ⟨ha.1, ?_⟩
  intro f hf
  let k := leftAdj (fun i => (a i)⁻¹) f
  have hk : (∑ g, k g) = 0 := by dsimp [k]; rw [leftAdj_sum, hf, mul_zero]
  have hid : energy k = ∑ g, leftAdj a k g * f g := by
    simpa only [energy, k, pow_two] using inverse_adjoint a k f
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (leftAdj a k) f
  have hb := ha.2 k hk
  have he := energy_nonneg f
  have hsq : (energy k)^2 ≤ (l^2 * energy f) * energy k := by
    calc
      _ = (∑ g, leftAdj a k g * f g)^2 := congrArg (fun x : ℝ => x^2) hid
      _ ≤ energy (leftAdj a k) * energy f := hc
      _ ≤ (l^2 * energy k) * energy f := mul_le_mul_of_nonneg_right hb he
      _ = _ := by ring
  by_cases hz : energy k = 0
  · change energy k ≤ _
    rw [hz]
    positivity
  · have hp : 0 < energy k := lt_of_le_of_ne (energy_nonneg _) (Ne.symm hz)
    change energy k ≤ _
    by_contra hbad
    have hprod := mul_pos (sub_pos.mpr (lt_of_not_ge hbad)) hp
    nlinarith [hsq]

/-- Disjoint labels, rather than set union, preserve repeated generators. -/
def symmetrize (a : I → G) : I ⊕ I → G := Sum.elim a (fun i => (a i)⁻¹)

def symmetrizeInverse (a : I → G) : InverseLabels (symmetrize a) where
  pairing := Equiv.sumComm I I
  involutive := by intro i; cases i <;> rfl
  inverse := by intro i; cases i <;> simp [symmetrize]

theorem leftAdj_symmetrize (a : I → G) (f : G → ℝ) :
    leftAdj (symmetrize a) f =
      fun g => leftAdj a f g + leftAdj (fun i => (a i)⁻¹) f g := by
  funext g
  simp [leftAdj, symmetrize, Fintype.sum_sum_type]

/-- Uniform loss at most two in unnormalized bound, with degree doubled.
This supplies inverse occurrences after any genuine amplification theorem. -/
theorem symmetrize_spectral (a : I → G) {l : ℝ}
    (ha : SpectralBound (leftAdj a) l) :
    SpectralBound (leftAdj (symmetrize a)) (2 * l) := by
  have he : leftAdj (symmetrize a) =
      (fun f g => leftAdj a f g + leftAdj (fun i => (a i)⁻¹) f g) :=
    funext (leftAdj_symmetrize a)
  rw [he]
  simpa [two_mul] using spectral_add ha (inverse_spectral a ha)
end Symmetrization
end FractionalDimension.CongruenceExpanders
