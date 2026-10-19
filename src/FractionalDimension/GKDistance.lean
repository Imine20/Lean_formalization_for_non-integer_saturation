import FractionalDimension.SeedRank
import FractionalDimension.CSSDistance

/-!
Partial distance infrastructure for the actual occurrence-labelled Tanner seed.
No global distance theorem is asserted. Product expansion is a hypothesis about
binary subspaces, and the spectral hypothesis acts on real zero-mean vectors.
-/
namespace FractionalDimension.GKDistance
open scoped BigOperators

section Local
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def weight {K : Type*} [Fintype K] {V : Type*} [Zero V] (x : K → V) : ℕ := by
  classical
  exact (Finset.univ.filter fun k => x k ≠ 0).card

noncomputable def gridWeight (x : I → J → F2) : ℕ :=
  ∑ j, weight (fun i => x i j)

noncomputable def nonzeroCols (x : I → J → F2) : ℕ :=
  weight (fun j => (fun i => x i j))

noncomputable def nonzeroRows (x : I → J → F2) : ℕ := weight x

def colSpace (CA : Submodule F2 (I → F2)) : Submodule F2 (I → J → F2) where
  carrier := {x | ∀ j, (fun i => x i j) ∈ CA}
  zero_mem' := fun _ => CA.zero_mem
  add_mem' hx hy := fun j => CA.add_mem (hx j) (hy j)
  smul_mem' a _ hx := fun j => CA.smul_mem a (hx j)

def rowSpace (CB : Submodule F2 (J → F2)) : Submodule F2 (I → J → F2) where
  carrier := {x | ∀ i, x i ∈ CB}
  zero_mem' := fun _ => CB.zero_mem
  add_mem' hx hy := fun i => CB.add_mem (hx i) (hy i)
  smul_mem' a _ hx := fun i => CB.smul_mem a (hx i)

/-- Honest robust-product hypothesis; Delta is the common local length.
Membership in the sum is independent of the quantitative decomposition. -/
def ProductExpansion (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (rho Delta : ℝ) : Prop :=
  ∀ z ∈ colSpace (J := J) CA ⊔ rowSpace (I := I) CB,
    ∃ c ∈ colSpace CA, ∃ r ∈ rowSpace CB, z = c + r ∧
      rho * Delta * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) ≤ gridWeight z

@[simp] theorem weight_eq_zero {K V : Type*} [Fintype K] [Zero V] (x : K → V) :
    weight x = 0 ↔ x = 0 := by
  classical
  simp only [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext k
    by_contra hk
    exact h (Finset.mem_univ k) hk
  · intro h k _ hk
    exact hk (congrFun h k)

 theorem active_pos {z c r : I → J → F2} (hz : z ≠ 0) (h : z = c + r) :
    1 ≤ nonzeroCols c + nonzeroRows r := by
  by_contra hn
  have hc : nonzeroCols c = 0 := by omega
  have hr : nonzeroRows r = 0 := by omega
  have hc' : c = 0 := by
    have he := (weight_eq_zero _).mp hc
    funext i j
    exact congrFun (congrFun he j) i
  have hr' : r = 0 := (weight_eq_zero _).mp hr
  exact hz (by simp [h, hc', hr'])

/-- A nonzero word in the genuine sum code has local weight at least rho Delta. -/
theorem sumCode_distance {CA : Submodule F2 (I → F2)}
    {CB : Submodule F2 (J → F2)} {rho Delta : ℝ}
    (h : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (z : I → J → F2) (hz : z ∈ colSpace CA ⊔ rowSpace CB) (hne : z ≠ 0) :
    rho * Delta ≤ gridWeight z := by
  obtain ⟨c, hc, r, hr, heq, hb⟩ := h z hz
  have hn : (1 : ℝ) ≤ (nonzeroCols c + nonzeroRows r : ℕ) := by
    exact_mod_cast active_pos hne heq
  have hb1 : rho * Delta ≤ rho * Delta * ((nonzeroCols c + nonzeroRows r : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hn hpos
  exact hb1.trans hb

noncomputable def singleCol [DecidableEq J] (j : J) (u : I → F2) : I → J → F2 :=
  fun i k => if k = j then u i else 0

@[simp] theorem gridWeight_singleCol [DecidableEq J] (j : J) (u : I → F2) :
    gridWeight (singleCol j u) = weight u := by
  classical
  unfold gridWeight
  have he (k : J) : weight (fun i => singleCol j u i k) = if k = j then weight u else 0 := by
    by_cases hk : k = j
    · simp [singleCol, hk]
    · simp [singleCol, hk, weight]
  simp_rw [he]
  simp

/-- GK Lemma 9, the A factor, with explicit nonempty other coordinate set. -/
theorem factorA_distance {CA : Submodule F2 (I → F2)}
    {CB : Submodule F2 (J → F2)} {rho Delta : ℝ}
    (h : ProductExpansion CA CB rho Delta) (hpos : 0 ≤ rho * Delta)
    (j : J) (u : I → F2) (hu : u ∈ CA) (hne : u ≠ 0) :
    rho * Delta ≤ weight u := by
  classical
  have hm : singleCol j u ∈ colSpace (J := J) CA := by
    change ∀ k, (fun i => singleCol j u i k) ∈ CA
    intro k
    by_cases hk : k = j
    · simpa [singleCol, hk] using hu
    · simp only [singleCol, hk, ite_false]
      exact CA.zero_mem
  have hn : singleCol j u ≠ 0 := by
    intro he
    apply hne
    funext i
    simpa [singleCol] using congrFun (congrFun he i) j
  simpa using sumCode_distance h hpos (singleCol j u) (show singleCol j u ∈ colSpace CA ⊔ rowSpace CB from Submodule.mem_sup_left hm) hn

end Local

section Spectral
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

/-- Unnormalized adjacency; occurrence labels are summed with multiplicity. -/
def leftAdj (a : I → G) (f : G → ℝ) (g : G) : ℝ := ∑ i, f (a i * g)
def rightAdj (b : J → G) (f : G → ℝ) (g : G) : ℝ := ∑ j, f (g * b j)
def energy (f : G → ℝ) : ℝ := ∑ g, (f g)^2

def SpectralBound (T : (G → ℝ) → G → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ f, (∑ g, f g) = 0 → energy (T f) ≤ lam^2 * energy f

theorem leftAdj_sum (a : I → G) (f : G → ℝ) :
    (∑ g, leftAdj a f g) = (Fintype.card I : ℝ) * ∑ g, f g := by
  unfold leftAdj
  rw [Finset.sum_comm]
  have he (i : I) : (∑ g, f (a i * g)) = ∑ g, f g := Equiv.sum_comp (Equiv.mulLeft (a i)) f
  simp_rw [he]
  simp [nsmul_eq_mul]

theorem rightAdj_sum (b : J → G) (f : G → ℝ) :
    (∑ g, rightAdj b f g) = (Fintype.card J : ℝ) * ∑ g, f g := by
  unfold rightAdj
  rw [Finset.sum_comm]
  have he (j : J) : (∑ g, f (g * b j)) = ∑ g, f g := Equiv.sum_comp (Equiv.mulRight (b j)) f
  simp_rw [he]
  simp [nsmul_eq_mul]

/-- Left and right actions commute even for nonabelian G. -/
theorem adjacency_commute (a : I → G) (b : J → G) (f : G → ℝ) :
    leftAdj a (rightAdj b f) = rightAdj b (leftAdj a f) := by
  funext g
  simp only [leftAdj, rightAdj, mul_assoc]
  exact Finset.sum_comm

/-- The actual 00--11 diagonal adjacency inherits the product spectral bound. -/
theorem diagonal_spectral (a : I → G) (b : J → G) (la lb : ℝ)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb) :
    SpectralBound (fun f => leftAdj a (rightAdj b f)) (la * lb) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro f hf
  have hz : (∑ g, rightAdj b f g) = 0 := by rw [rightAdj_sum, hf, mul_zero]
  calc
    energy (leftAdj a (rightAdj b f)) ≤ la^2 * energy (rightAdj b f) := ha.2 _ hz
    _ ≤ la^2 * (lb^2 * energy f) := mul_le_mul_of_nonneg_left (hb.2 f hf) (sq_nonneg la)
    _ = (la * lb)^2 * energy f := by ring

/-- Squared mixing estimate on real zero-mean vectors, with no simple-graph
conversion that would discard repeated occurrence labels. -/
theorem diagonal_mixing_sq (a : I → G) (b : J → G) (la lb : ℝ)
    (ha : SpectralBound (leftAdj a) la) (hb : SpectralBound (rightAdj b) lb)
    (f k : G → ℝ) (hk : (∑ g, k g) = 0) :
    (∑ g, f g * leftAdj a (rightAdj b k) g)^2 ≤
      energy f * ((la * lb)^2 * energy k) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (leftAdj a (rightAdj b k))
  exact hcs.trans (mul_le_mul_of_nonneg_left
    ((diagonal_spectral a b la lb ha hb).2 k hk) (Finset.sum_nonneg fun g _ => sq_nonneg (f g)))
end Spectral
end FractionalDimension.GKDistance
