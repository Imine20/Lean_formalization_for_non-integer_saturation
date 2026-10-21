import ConductorTower20261016.FiniteEnergy

/-! Actual finite subgroup averaging. The right-kernel projection commutes
with every LEFT translation. Counting normalization and all cross terms are
proved rather than supplied as a decomposition certificate. -/
open scoped BigOperators
namespace KernelAveraging20261016
open ConductorTower20261016
noncomputable section
variable {G : Type*} [Group G]

def averageRight (K : Subgroup G) [Fintype K] (f : G → ℝ) (x : G) : ℝ :=
  (∑ k : K, f (x*k)) / Fintype.card K

theorem averageRight_add (K : Subgroup G) [Fintype K] (f g : G → ℝ) :
    averageRight K (f+g) = averageRight K f+averageRight K g := by
  ext x
  simp [averageRight,Finset.sum_add_distrib,add_div]

theorem averageRight_sub (K : Subgroup G) [Fintype K] (f g : G → ℝ) :
    averageRight K (f-g) = averageRight K f-averageRight K g := by
  ext x
  simp [averageRight,Finset.sum_sub_distrib,sub_div]

theorem averageRight_invariant (K : Subgroup G) [Fintype K]
    (f : G → ℝ) (k : K) (x : G) :
    averageRight K f (x*k) = averageRight K f x := by
  unfold averageRight
  congr 1
  simpa only [Equiv.coe_mulLeft,Subgroup.coe_mul,mul_assoc] using
    Equiv.sum_comp (Equiv.mulLeft k) (fun h : K => f (x*h))

theorem averageRight_of_invariant (K : Subgroup G) [Fintype K]
    (f : G → ℝ) (hf : ∀ x (k : K), f (x*k)=f x) : averageRight K f=f := by
  ext x
  simp only [averageRight,hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ (f x) (by exact_mod_cast Fintype.card_ne_zero)

theorem averageRight_idempotent (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    averageRight K (averageRight K f)=averageRight K f :=
  averageRight_of_invariant K _ (fun x k => averageRight_invariant K f k x)

theorem averageRight_left (K : Subgroup G) [Fintype K] (a : G) (f : G → ℝ) :
    averageRight K (fun x => f (a*x)) = fun x => averageRight K f (a*x) := by
  ext x
  simp only [averageRight,mul_assoc]

variable [Fintype G]

def pair (f g : G → ℝ) : ℝ := ∑ x, f x*g x

theorem sum_averageRight (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    (∑ x, averageRight K f x)=∑ x, f x := by
  simp only [averageRight,←Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [sum_right_translate,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem pair_averageRight (K : Subgroup G) [Fintype K] (f g : G → ℝ) :
    pair (averageRight K f) g=pair f (averageRight K g) := by
  have hreindex (k : K) :
      (∑ x, f (x*k)*g x)=(∑ x, f x*g (x*(k:G)⁻¹)) := by
    simpa only [mul_inv_cancel_right] using
      sum_right_translate (k:G) (fun x => f x*g (x*(k:G)⁻¹))
  calc
    pair (averageRight K f) g =
        (∑ k : K, ∑ x, f (x*k)*g x)/(Fintype.card K:ℝ) := by
      unfold pair averageRight
      simp only [div_mul_eq_mul_div,Finset.sum_mul,←Finset.sum_div]
      rw [Finset.sum_comm]
    _ = (∑ x, ∑ k : K, f x*g (x*(k:G)⁻¹))/(Fintype.card K:ℝ) := by
      simp_rw [hreindex]
      rw [Finset.sum_comm]
    _ = pair f (averageRight K g) := by
      unfold pair averageRight
      simp only [←mul_div_assoc,Finset.mul_sum,←Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      simpa only [Equiv.inv_apply,Subgroup.coe_inv] using
        Equiv.sum_comp (Equiv.inv K) (fun k : K => f x*g (x*k))

end
end KernelAveraging20261016
