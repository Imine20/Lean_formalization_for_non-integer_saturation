import FractionalDimension.CayleyAmplification
namespace FractionalDimension.CongruenceExpanders
open scoped BigOperators
open GKDistance
section
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

theorem energy_scale (c : ℝ) (f : G → ℝ) :
    energy (fun g => c * f g) = c^2 * energy f := by
  simp only [energy, mul_pow, Finset.mul_sum]

theorem spectral_scale {T : (G → ℝ) → G → ℝ} {l : ℝ}
    (h : SpectralBound T l) (c : ℝ) (hc : 0 ≤ c) :
    SpectralBound (fun f g => c * T f g) (c * l) := by
  refine ⟨mul_nonneg hc h.1, ?_⟩
  intro f hf
  rw [energy_scale]
  calc
    _ ≤ c^2 * (l^2 * energy f) := mul_le_mul_of_nonneg_left (h.2 f hf) (sq_nonneg _)
    _ = _ := by ring

noncomputable def normalizedAdj (a : I → G) (f : G → ℝ) (g : G) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * leftAdj a f g

/-- Exact normalization, with the positive degree hypothesis explicit. -/
theorem normalized_iff (a : I → G) [Nonempty I] (r : ℝ) :
    SpectralBound (normalizedAdj a) r ↔
      SpectralBound (leftAdj a) ((Fintype.card I : ℝ) * r) := by
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h
    have he : (fun f g => (Fintype.card I : ℝ) * normalizedAdj a f g) = leftAdj a := by
      funext f g
      simp [normalizedAdj, ← mul_assoc, ne_of_gt hd]
    simpa only [he] using spectral_scale h _ (le_of_lt hd)
  · intro h
    have ht := spectral_scale h (Fintype.card I : ℝ)⁻¹ (inv_nonneg.mpr (le_of_lt hd))
    change SpectralBound (normalizedAdj a)
      ((Fintype.card I : ℝ)⁻¹ * ((Fintype.card I : ℝ) * r)) at ht
    simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd), one_mul] using ht

/-- Copying all labels r times multiplies the unnormalized adjacency by r. -/
def replicateLabels (a : I → G) : I × J → G := fun p => a p.1

theorem leftAdj_replicate (a : I → G) (f : G → ℝ) :
    leftAdj (replicateLabels (J := J) a) f =
      fun g => (Fintype.card J : ℝ) * leftAdj a f g := by
  funext g
  simp [leftAdj, replicateLabels, Fintype.sum_prod_type, Finset.mul_sum, mul_comm]

theorem replicate_spectral (a : I → G) {l : ℝ}
    (ha : SpectralBound (leftAdj a) l) :
    SpectralBound (leftAdj (replicateLabels (J := J) a)) ((Fintype.card J : ℝ) * l) := by
  have he : leftAdj (replicateLabels (J := J) a) =
      (fun f g => (Fintype.card J : ℝ) * leftAdj a f g) := funext (leftAdj_replicate a)
  rw [he]
  exact spectral_scale ha _ (Nat.cast_nonneg _)

def replicateInverse {a : I → G} (h : InverseLabels a) :
    InverseLabels (replicateLabels (J := J) a) where
  pairing := h.pairing.prodCongr (Equiv.refl J)
  involutive := by
    intro p
    rcases p with ⟨i,j⟩
    exact Prod.ext (h.involutive i) rfl
  inverse := by intro p; exact h.inverse p.1

/-- Full occurrence adjacency is always degree-bounded, independent of gap. -/
theorem degree_spectral (a : I → G) :
    SpectralBound (leftAdj a) (Fintype.card I) := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  intro f _
  have hi (g : G) : (leftAdj a f g)^2 ≤
      (Fintype.card I : ℝ) * ∑ i, (f (a i * g))^2 := by
    simpa [leftAdj] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ))
        (fun i => f (a i * g))
  calc
    energy (leftAdj a f) ≤ ∑ g, (Fintype.card I : ℝ) * ∑ i, (f (a i * g))^2 :=
      Finset.sum_le_sum fun g _ => hi g
    _ = (Fintype.card I : ℝ)^2 * energy f := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have he (i : I) : (∑ g, (f (a i * g))^2) = energy f :=
        Equiv.sum_comp (Equiv.mulLeft (a i)) (fun g => (f g)^2)
      simp_rw [he]
      simp [pow_two, mul_assoc]

/-- Dirichlet energy for actual occurrence translations. -/
def dirichlet (a : I → G) (f : G → ℝ) : ℝ :=
  ∑ i, ∑ g, (f (a i * g) - f g)^2

theorem dirichlet_identity (a : I → G) (f : G → ℝ) :
    dirichlet a f = 2 * ((Fintype.card I : ℝ) * energy f -
      ∑ g, f g * leftAdj a f g) := by
  have he (i : I) : (∑ g, (f (a i * g))^2) = energy f :=
    Equiv.sum_comp (Equiv.mulLeft (a i)) (fun g => (f g)^2)
  simp only [dirichlet, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [he]
  have hc : (∑ i, ∑ g, 2 * f (a i * g) * f g) =
      2 * ∑ g, f g * leftAdj a f g := by
    rw [Finset.sum_comm]
    simp only [leftAdj, Finset.mul_sum]
    congr 1
    funext g
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card I : ℝ) * energy f - _ + (Fintype.card I : ℝ) * energy f = _
  ring

/-- A one-sided Poincare inequality gives a strict two-sided bound after
adding d identity occurrences. This isolates the analytic congruence input
without confusing it with an absolute spectral bound. -/
theorem lazy_of_poincare (a : I → G) {κ : ℝ}
    (hk : 0 ≤ κ) (hkd : κ ≤ Fintype.card I)
    (hp : ∀ f : G → ℝ, (∑ g, f g) = 0 → 2 * κ * energy f ≤ dirichlet a f) :
    SpectralBound (fun f g => leftAdj a f g + (Fintype.card I : ℝ) * f g)
      (2 * Fintype.card I - κ / 2) := by
  have hd : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  refine ⟨by linarith, ?_⟩
  intro f hf
  have hb := (degree_spectral a).2 f hf
  have hi := hp f hf
  rw [dirichlet_identity] at hi
  have he := energy_nonneg f
  have hid : energy (fun g => leftAdj a f g + (Fintype.card I : ℝ) * f g) =
      energy (leftAdj a f) + 2 * (Fintype.card I : ℝ) *
        (∑ g, f g * leftAdj a f g) + (Fintype.card I : ℝ)^2 * energy f := by
    simp only [energy, add_sq, mul_pow, Finset.sum_add_distrib]
    simp_rw [show ∀ g, 2 * leftAdj a f g * ((Fintype.card I : ℝ) * f g) =
      2 * (Fintype.card I : ℝ) * (f g * leftAdj a f g) by intro g; ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hid]
  have hm := mul_le_mul_of_nonneg_left hi hd
  have hs := mul_nonneg (sq_nonneg κ) he
  nlinarith
end
end FractionalDimension.CongruenceExpanders

namespace FractionalDimension.CongruenceExpanders
open scoped BigOperators
open GKDistance
section Lazy
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

def lazyLabels (a : I → G) : I ⊕ I → G := Sum.elim a (fun _ => 1)

def lazyInverse {a : I → G} (h : InverseLabels a) : InverseLabels (lazyLabels a) where
  pairing := h.pairing.sumCongr (Equiv.refl I)
  involutive := by
    intro i
    cases i with
    | inl i => exact congrArg Sum.inl (h.involutive i)
    | inr i => rfl
  inverse := by intro i; cases i <;> simp [lazyLabels, h.inverse]

theorem leftAdj_lazy (a : I → G) :
    leftAdj (lazyLabels a) = fun f g => leftAdj a f g + (Fintype.card I : ℝ) * f g := by
  funext f g
  simp [leftAdj, lazyLabels, Fintype.sum_sum_type]

/-- Concrete inverse-labeled occurrence realization of the lazy Poincare bound. -/
theorem lazy_spectral (a : I → G) {κ : ℝ} (hk : 0 ≤ κ) (hkd : κ ≤ Fintype.card I)
    (hp : ∀ f : G → ℝ, (∑ g, f g) = 0 → 2 * κ * energy f ≤ dirichlet a f) :
    SpectralBound (leftAdj (lazyLabels a)) (2 * Fintype.card I - κ / 2) := by
  rw [leftAdj_lazy]
  exact lazy_of_poincare a hk hkd hp

theorem lazy_strict_gap {κ : ℝ} (hk : 0 < κ) :
    2 * (Fintype.card I : ℝ) - κ / 2 < Fintype.card (I ⊕ I) := by
  simp only [Fintype.card_sum, Nat.cast_add]
  linarith
end Lazy
end FractionalDimension.CongruenceExpanders

namespace FractionalDimension.CongruenceExpanders
open scoped BigOperators
open GKDistance
section Poincare
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

theorem spectral_mono {T : (G → ℝ) → G → ℝ} {l r : ℝ}
    (h : SpectralBound T l) (hlr : l ≤ r) : SpectralBound T r := by
  refine ⟨h.1.trans hlr, ?_⟩
  intro f hf
  exact (h.2 f hf).trans (mul_le_mul_of_nonneg_right
    (sq_le_sq₀ h.1 (h.1.trans hlr) |>.mpr hlr) (energy_nonneg f))

/-- The spectral interface implies the usual discrete Poincare inequality.
The reverse passage needs laziness to control the negative spectrum. -/
theorem spectral_poincare (a : I → G) {l : ℝ}
    (ha : SpectralBound (leftAdj a) l) (f : G → ℝ) (hf : (∑ g, f g) = 0) :
    2 * ((Fintype.card I : ℝ) - l) * energy f ≤ dirichlet a f := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (leftAdj a f)
  have hb := ha.2 f hf
  have he := energy_nonneg f
  have hsq : (∑ g, f g * leftAdj a f g)^2 ≤ (l * energy f)^2 := by
    calc
      _ ≤ energy f * energy (leftAdj a f) := hc
      _ ≤ energy f * (l^2 * energy f) := mul_le_mul_of_nonneg_left hb he
      _ = _ := by ring
  have hcross : (∑ g, f g * leftAdj a f g) ≤ l * energy f := by
    have hp := mul_nonneg ha.1 he
    nlinarith
  rw [dirichlet_identity]
  nlinarith
end Poincare
end FractionalDimension.CongruenceExpanders
