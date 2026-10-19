import KernelAveraging20261016.FiniteProjection

/-! Exact old/new orthogonal energy splitting for actual finite subgroup
averaging. These statements do not assert a uniform congruence spectral gap. -/
open scoped BigOperators
namespace KernelAveraging20261016
open ConductorTower20261016
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

omit [Group G] in
theorem pair_comm (f g : G → ℝ) : pair f g=pair g f := by
  simp only [pair,mul_comm]

omit [Fintype G] in
theorem averageRight_remainder (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    averageRight K (f-averageRight K f)=0 := by
  rw [averageRight_sub,averageRight_idempotent,sub_self]

theorem pair_averageRight_remainder (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    pair (averageRight K f) (f-averageRight K f)=0 := by
  rw [pair_averageRight,averageRight_remainder]
  simp [pair]

theorem sum_sq_split (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    (∑ x, (f x)^2)=(∑ x, (averageRight K f x)^2)+
      ∑ x, ((f-averageRight K f) x)^2 := by
  have ho := pair_averageRight_remainder K f
  unfold pair at ho
  calc
    _ = ∑ x, ((averageRight K f x)^2+((f-averageRight K f) x)^2+
        2*(averageRight K f x*(f-averageRight K f) x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Pi.sub_apply]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ho]
      ring

theorem normSq_split (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    normSq f=normSq (averageRight K f)+normSq (f-averageRight K f) := by
  unfold normSq
  rw [sum_sq_split K f,add_div]

theorem displacement_split (K : Subgroup G) [Fintype K] (a : G) (f : G → ℝ) :
    displacement a f=displacement a (averageRight K f)+
      displacement a (f-averageRight K f) := by
  let d : G → ℝ := fun x => f (a*x)-f x
  have hEd : averageRight K d=fun x => averageRight K f (a*x)-averageRight K f x := by
    change averageRight K ((fun x => f (a*x))-f)=_
    rw [averageRight_sub,averageRight_left]
    rfl
  have hnew : d-averageRight K d=fun x =>
      (f-averageRight K f) (a*x)-(f-averageRight K f) x := by
    rw [hEd]
    ext x
    dsimp [d]
    ring
  have h := sum_sq_split K d
  rw [hnew,hEd] at h
  exact h

theorem rawEnergy_split (K : Subgroup G) [Fintype K] (s : List G) (f : G → ℝ) :
    rawEnergy s f=rawEnergy s (averageRight K f)+rawEnergy s (f-averageRight K f) := by
  induction s with
  | nil => simp [rawEnergy]
  | cons a s ih =>
    simp only [rawEnergy,List.map_cons,List.sum_cons] at ih ⊢
    rw [displacement_split K a f,ih]
    ring

theorem energy_split (K : Subgroup G) [Fintype K] (s : List G) (f : G → ℝ) :
    energy s f=energy s (averageRight K f)+energy s (f-averageRight K f) := by
  unfold energy
  rw [rawEnergy_split K s f,add_div]

theorem sum_remainder (K : Subgroup G) [Fintype K] (f : G → ℝ) :
    (∑ x, (f-averageRight K f) x)=0 := by
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,sum_averageRight,sub_self]

/-- The same fixed gap survives orthogonal old/new gluing without degradation.
Both summand estimates are honest hypotheses of this intermediate lemma. -/
theorem poincare_from_old_new (K : Subgroup G) [Fintype K] (s : List G)
    (g : ℝ) (f : G → ℝ)
    (hold : g*normSq (averageRight K f)≤energy s (averageRight K f))
    (hnew : g*normSq (f-averageRight K f)≤energy s (f-averageRight K f)) :
    g*normSq f≤energy s f := by
  rw [normSq_split K f,energy_split K s f,mul_add]
  exact add_le_add hold hnew

end
end KernelAveraging20261016
#print axioms KernelAveraging20261016.normSq_split
#print axioms KernelAveraging20261016.energy_split
#print axioms KernelAveraging20261016.poincare_from_old_new
