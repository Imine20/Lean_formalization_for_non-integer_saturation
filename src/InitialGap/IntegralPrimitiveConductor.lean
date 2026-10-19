import ConductorTower20261016.Reduction
import FractionalDimension.PrimitiveConductorDimension

/-!
# Primitive conductor for the actual integral modular group

This leaf descends the original representation on exactly the same complex
vector space. The only conductor condition is actual triviality on Gamma(3^n)
and actual nontriviality on Gamma(3^(n-1)). The finite-group dimension theorem
is an imported proved theorem, not a dimension certificate premise.

The ambient group is the full SL2(Z). No corresponding claim is made here
for arbitrary representations of the smaller principal subgroup Gamma(3).
This component does not prove a uniform ambient Poincare gap.
-/
namespace InitialGap.IntegralPrimitiveConductor20261016

open Matrix
open scoped MatrixGroups
open FractionalDimension.ConductorRestriction

abbrev IntegralGroup := SL(2, ℤ)

/-- Genuine entrywise reduction of the original integral matrix group. -/
def integralReduction (n : ℕ) : IntegralGroup →* G n :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod (3^n)))

/-- Exactly Gamma(3^n), including the trivial modulus at n=0. -/
def Gamma (n : ℕ) : Subgroup IntegralGroup := (integralReduction n).ker

instance gamma_normal (n : ℕ) : (Gamma n).Normal :=
  (integralReduction n).normal_ker

/-- Full integral surjectivity is a proved input theorem. -/
theorem integralReduction_surjective (n : ℕ) :
    Function.Surjective (integralReduction n) := by
  intro g
  exact ConductorTower20261016.integral_lift n g

@[simp] theorem reduction_integralReduction {m n : ℕ} (hmn : m ≤ n)
    (A : IntegralGroup) :
    reduction hmn (integralReduction n A) = integralReduction m A := by
  ext i j
  simp [integralReduction, reduction, ringReduction, SpecialLinearGroup.map_apply_coe]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Literal trivial action on the actual principal congruence subgroup. -/
def TrivialAt (n : ℕ) (ρ : Representation ℂ IntegralGroup V) : Prop :=
  ∀ A : IntegralGroup, integralReduction n A = 1 → ρ A = 1

/-- Genuine minimal conductor among adjacent powers of three. -/
def ExactConductor (n : ℕ) (ρ : Representation ℂ IntegralGroup V) : Prop :=
  TrivialAt n ρ ∧ ¬ TrivialAt (n-1) ρ

theorem trivialAt_iff_gamma (n : ℕ) (ρ : Representation ℂ IntegralGroup V) :
    TrivialAt n ρ ↔ ∀ A : IntegralGroup, A ∈ Gamma n → ρ A = 1 := Iff.rfl

theorem operators_equal_on_fibers (n : ℕ) (ρ : Representation ℂ IntegralGroup V)
    (h : TrivialAt n ρ) {A B : IntegralGroup}
    (hAB : integralReduction n A = integralReduction n B) : ρ A = ρ B := by
  have hk : integralReduction n (A * B⁻¹) = 1 := by simp [hAB]
  have he := congrArg (fun a => a * ρ B) (h (A * B⁻¹) hk)
  simpa [← map_mul, mul_assoc] using he

/-- The descended finite representation acts on exactly V, not a replacement. -/
noncomputable def descend (n : ℕ) (ρ : Representation ℂ IntegralGroup V)
    (h : TrivialAt n ρ) : Representation ℂ (G n) V where
  toFun g := ρ (Function.surjInv (integralReduction_surjective n) g)
  map_one' := by
    rw [operators_equal_on_fibers n ρ h (B := 1) (by
      simp only [map_one, Function.surjInv_eq])]
    exact map_one ρ
  map_mul' := by
    intro x y
    rw [← map_mul]
    apply operators_equal_on_fibers n ρ h
    simp only [Function.surjInv_eq, map_mul]

@[simp] theorem descend_apply (n : ℕ) (ρ : Representation ℂ IntegralGroup V)
    (h : TrivialAt n ρ) (A : IntegralGroup) :
    descend n ρ h (integralReduction n A) = ρ A := by
  apply operators_equal_on_fibers n ρ h
  exact Function.rightInverse_surjInv (integralReduction_surjective n) _

theorem descend_pullback (n : ℕ) (ρ : Representation ℂ IntegralGroup V)
    (h : TrivialAt n ρ) : (descend n ρ h).comp (integralReduction n) = ρ := by
  ext A v
  exact congrArg (fun f : V →ₗ[ℂ] V => f v) (descend_apply n ρ h A)

/-- Factorization through the true finite quotient is derived from actual invariance. -/
theorem trivialAt_iff_factors (n : ℕ) (ρ : Representation ℂ IntegralGroup V) :
    TrivialAt n ρ ↔ ∃ σ : Representation ℂ (G n) V,
      σ.comp (integralReduction n) = ρ := by
  constructor
  · intro h
    exact ⟨descend n ρ h, descend_pullback n ρ h⟩
  · rintro ⟨σ, rfl⟩ A hA
    simp [MonoidHom.comp_apply, hA]

/-- Minimal integral conductor is exactly the actual finite last-kernel condition. -/
theorem descend_new_iff (n : ℕ) (ρ : Representation ℂ IntegralGroup V)
    (h : TrivialAt n ρ) :
    NewConductor n (descend n ρ h) ↔ ¬ TrivialAt (n-1) ρ := by
  constructor
  · rintro ⟨g, hg, hne⟩ hlow
    obtain ⟨A, rfl⟩ := integralReduction_surjective n g
    apply hne
    rw [descend_apply]
    apply hlow
    exact (reduction_integralReduction (Nat.sub_le n 1) A).symm.trans hg
  · intro hlow
    by_contra hnew
    apply hlow
    intro A hA
    have hk : reduction (Nat.sub_le n 1) (integralReduction n A) = 1 := by
      rw [reduction_integralReduction, hA]
    have he : descend n ρ h (integralReduction n A) = 1 := by
      by_contra hne
      exact hnew ⟨integralReduction n A, hk, hne⟩
    simpa only [descend_apply] using he

/-- Exact original integral conductor forces a linear dimension lower bound.
No irreducibility, unitarity, eigenbasis, primitive-character or rank premise is used. -/
theorem exact_conductor_dimension [Module.Finite ℂ V]
    (n : ℕ) (hn : 2 ≤ n) (ρ : Representation ℂ IntegralGroup V)
    (hρ : ExactConductor n ρ) : 3^n ≤ 324 * Module.finrank ℂ V := by
  exact FractionalDimension.ConductorCharacters.primitive_conductor_dimension n hn
    (descend n ρ hρ.1) ((descend_new_iff n ρ hρ.1).mpr hρ.2)

/-- Equivalent statement using literal nonfactorization to the previous actual level. -/
theorem nonfactor_dimension [Module.Finite ℂ V]
    (n : ℕ) (hn : 2 ≤ n) (ρ : Representation ℂ IntegralGroup V)
    (h : TrivialAt n ρ)
    (hminimal : ¬ ∃ σ : Representation ℂ (G (n-1)) V,
      σ.comp (integralReduction (n-1)) = ρ) :
    3^n ≤ 324 * Module.finrank ℂ V := by
  apply exact_conductor_dimension n hn ρ
  exact ⟨h, fun hlow => hminimal ((trivialAt_iff_factors (n-1) ρ).mp hlow)⟩

end InitialGap.IntegralPrimitiveConductor20261016
