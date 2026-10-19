import KernelAveraging20261016.FiniteEnergyProjection

/-! Canonical finite quotient descent and exact normalized old/new gluing.
A section is used only to express descended functions; the kernel average is
proved constant on actual fibers, and no equality of quotient models is assumed. -/
open scoped BigOperators Classical
namespace KernelAveraging20261016
open ConductorTower20261016
noncomputable section
variable {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]

def sectionOf (p : G →* H) (hp : Function.Surjective p) (y : H) : G :=
  Classical.choose (hp y)

omit [Fintype G] [Fintype H] in
@[simp] theorem sectionOf_spec (p : G →* H) (hp : Function.Surjective p) (y : H) :
    p (sectionOf p hp y)=y := Classical.choose_spec (hp y)

def fiberCoordinates (p : G →* H) (hp : Function.Surjective p) : G ≃ H × p.ker where
  toFun x := (p x,⟨(sectionOf p hp (p x))⁻¹*x,by
    simp only [MonoidHom.mem_ker,map_mul,map_inv,sectionOf_spec,inv_mul_cancel]⟩)
  invFun y := sectionOf p hp y.1*y.2
  left_inv x := by simp only [mul_inv_cancel_left]
  right_inv y := by
    rcases y with ⟨y,k⟩
    have hk : p (k:G)=1 := k.property
    apply Prod.ext
    · simp only [map_mul,sectionOf_spec,hk,mul_one]
    · apply Subtype.ext
      simp only [map_mul,sectionOf_spec,hk,mul_one,inv_mul_cancel_left]

theorem card_quotient_kernel (p : G →* H) (hp : Function.Surjective p) :
    Fintype.card G=Fintype.card H*Fintype.card p.ker := by
  exact (Fintype.card_congr (fiberCoordinates p hp)).trans (Fintype.card_prod H p.ker)

theorem sum_pullback (p : G →* H) (hp : Function.Surjective p) (f : H → ℝ) :
    (∑ x : G, f (p x))=(Fintype.card p.ker:ℝ)*∑ y:H, f y := by
  calc
    (∑ x : G, f (p x))=(∑ y : H × p.ker, f y.1) :=
      Equiv.sum_comp (fiberCoordinates p hp) (fun y : H × p.ker => f y.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [←Finset.mul_sum]

theorem normSq_pullback (p : G →* H) (hp : Function.Surjective p) (f : H → ℝ) :
    normSq (f ∘ p)=normSq f := by
  have hk : (Fintype.card p.ker:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold normSq
  simp only [Function.comp_apply]
  rw [sum_pullback p hp (fun y => (f y)^2),card_quotient_kernel p hp]
  simp only [Nat.cast_mul]
  rw [mul_comm (Fintype.card H:ℝ)]
  exact mul_div_mul_left _ _ hk

theorem displacement_pullback (p : G →* H) (hp : Function.Surjective p)
    (a : G) (f : H → ℝ) :
    displacement a (f ∘ p)=(Fintype.card p.ker:ℝ)*displacement (p a) f := by
  unfold displacement
  simp only [Function.comp_apply,map_mul]
  exact sum_pullback p hp (fun y => (f (p a*y)-f y)^2)

theorem rawEnergy_pullback (p : G →* H) (hp : Function.Surjective p)
    (s : List G) (f : H → ℝ) :
    rawEnergy s (f ∘ p)=(Fintype.card p.ker:ℝ)*rawEnergy (s.map p) f := by
  induction s with
  | nil => simp [rawEnergy]
  | cons a s ih =>
    simp only [rawEnergy,List.map_cons,List.sum_cons] at ih ⊢
    rw [displacement_pullback p hp a f,ih]
    ring

theorem energy_pullback (p : G →* H) (hp : Function.Surjective p)
    (s : List G) (f : H → ℝ) :
    energy s (f ∘ p)=energy (s.map p) f := by
  have hk : (Fintype.card p.ker:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold energy
  rw [rawEnergy_pullback p hp s f,card_quotient_kernel p hp]
  simp only [Nat.cast_mul,List.length_map]
  rw [show 2*((Fintype.card H:ℝ)*(Fintype.card p.ker:ℝ))*s.length=
    (Fintype.card p.ker:ℝ)*(2*(Fintype.card H:ℝ)*s.length) by ring]
  exact mul_div_mul_left _ _ hk

def descended (p : G →* H) (hp : Function.Surjective p) (f : G → ℝ) (y : H) : ℝ :=
  averageRight p.ker f (sectionOf p hp y)

omit [Fintype H] in
theorem descended_pullback (p : G →* H) (hp : Function.Surjective p) (f : G → ℝ) :
    descended p hp f ∘ p=averageRight p.ker f := by
  ext x
  let k : p.ker := ⟨(sectionOf p hp (p x))⁻¹*x,by
    simp only [MonoidHom.mem_ker,map_mul,map_inv,sectionOf_spec,inv_mul_cancel]⟩
  have hk : sectionOf p hp (p x)*(k:G)=x := by
    dsimp [k]
    simp only [mul_inv_cancel_left]
  have he := averageRight_invariant p.ker f k (sectionOf p hp (p x))
  rw [hk] at he
  exact he.symm

theorem sum_descended_zero (p : G →* H) (hp : Function.Surjective p)
    (f : G → ℝ) (hf : (∑ x,f x)=0) : (∑ y,descended p hp f y)=0 := by
  have hk : (Fintype.card p.ker:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have h := sum_pullback p hp (descended p hp f)
  have he : (∑ x,descended p hp f (p x))=∑ x,averageRight p.ker f x := by
    exact Finset.sum_congr rfl (fun x hx => congrFun (descended_pullback p hp f) x)
  rw [he,sum_averageRight,hf] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hk

/-- A true downstairs Poincare inequality lifts to the actual old part with
exactly the same normalized gap. -/
theorem old_poincare (p : G →* H) (hp : Function.Surjective p) (s : List G)
    (g : ℝ) (hdown : ∀ f:H→ℝ, (∑ y,f y)=0 → g*normSq f≤energy (s.map p) f)
    (f : G→ℝ) (hf : (∑ x,f x)=0) :
    g*normSq (averageRight p.ker f)≤energy s (averageRight p.ker f) := by
  have h := hdown (descended p hp f) (sum_descended_zero p hp f hf)
  have hn := normSq_pullback p hp (descended p hp f)
  have he := energy_pullback p hp s (descended p hp f)
  rw [descended_pullback] at hn he
  rw [hn,he]
  exact h

/-- An honest intermediate reduction: proving the SAME fixed gap on the new
kernel-mean-zero part and downstairs proves it for EVERY upstairs function.
The estimate on the new part is not asserted by this theorem. -/
theorem poincare_from_quotient_and_new (p : G →* H) (hp : Function.Surjective p)
    (s : List G) (g : ℝ)
    (hdown : ∀ f:H→ℝ, (∑ y,f y)=0 → g*normSq f≤energy (s.map p) f)
    (hnew : ∀ f:G→ℝ, (∑ x,f x)=0 → averageRight p.ker f=0 →
      g*normSq f≤energy s f) :
    ∀ f:G→ℝ, (∑ x,f x)=0 → g*normSq f≤energy s f := by
  intro f hf
  exact poincare_from_old_new p.ker s g f
    (old_poincare p hp s g hdown f hf)
    (hnew _ (sum_remainder p.ker f) (averageRight_remainder p.ker f))

end
end KernelAveraging20261016
#print axioms KernelAveraging20261016.energy_pullback
#print axioms KernelAveraging20261016.descended_pullback
#print axioms KernelAveraging20261016.poincare_from_quotient_and_new
