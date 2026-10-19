import FractionalDimension.StageCoordinates
import Mathlib.Order.Interval.Finset.Fin

namespace FractionalDimension.CarrierGeometry

theorem stageCoordinate_strictMono (S : SubdivisionData) : StrictMono (stageCoordinate S.ratios) :=
  strictMono_nat_of_lt_succ (stageCoordinate_succ_strict S)

noncomputable def completedStages (S : SubdivisionData) (X : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin S.ratios.length =>
    2*stageCoordinate S.ratios (i.val+1)≤X)).card

theorem completedStages_le (S : SubdivisionData) (X : ℕ) :
    completedStages S X≤S.ratios.length := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

theorem completedStages_mono (S : SubdivisionData) : Monotone (completedStages S) := by
  classical
  intro X Y hXY
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans hXY⟩

/-- Completed stages are exactly an initial segment, as proved from the
actual strictly increasing licensed stage positions. -/
theorem stage_index_lt_completed_iff (S : SubdivisionData) (X : ℕ)
    (i : Fin S.ratios.length) :
    i.val<completedStages S X ↔ 2*stageCoordinate S.ratios (i.val+1)≤X := by
  classical
  let U := Finset.univ.filter (fun j : Fin S.ratios.length =>
    2*stageCoordinate S.ratios (j.val+1)≤X)
  have hmono := (stageCoordinate_strictMono S).monotone
  constructor
  · intro hi
    by_contra hnot
    have hsub : U⊆Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra hge
      have hij : i.val≤j.val := by exact_mod_cast le_of_not_gt hge
      have hp := hmono (Nat.succ_le_succ hij)
      simp only [Nat.succ_eq_add_one] at hp
      have hbound := (Finset.mem_filter.mp hj).2
      exact hnot (by omega)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    change i.val<U.card at hi
    omega
  · intro hstage
    have hsub : Finset.Iic i⊆U := by
      intro j hj
      have hji : j.val ≤ i.val := by exact_mod_cast Finset.mem_Iic.mp hj
      have hp := hmono (Nat.succ_le_succ hji)
      simp only [Nat.succ_eq_add_one] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    change i.val<U.card
    omega

@[simp] theorem completedStages_zero (S : SubdivisionData) : completedStages S 0=0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hpos := stageCoordinate_succ_pos S i.val
  have hbound := (Finset.mem_filter.mp hi).2
  omega

/-- A unit coordinate step changes the stage count only at its unique actual
licensed stage; the exact finite fiber is counted with no continuity premise. -/
theorem completedStages_succ (S : SubdivisionData) (X : ℕ) :
    completedStages S (X+1)=completedStages S X+
      (Finset.univ.filter (fun i : Fin S.ratios.length =>
        2*stageCoordinate S.ratios (i.val+1)=X+1)).card := by
  classical
  let U := Finset.univ.filter (fun i : Fin S.ratios.length =>
    2*stageCoordinate S.ratios (i.val+1)≤X)
  let E := Finset.univ.filter (fun i : Fin S.ratios.length =>
    2*stageCoordinate S.ratios (i.val+1)=X+1)
  have heq : Finset.univ.filter (fun i : Fin S.ratios.length =>
      2*stageCoordinate S.ratios (i.val+1)≤X+1)=U∪E := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,U,E]
    omega
  have hdis : Disjoint U E := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    omega
  change _=U.card+E.card
  rw [completedStages,heq,Finset.card_union_of_disjoint hdis]

theorem completedStages_unit_step (S : SubdivisionData) (X : ℕ) :
    completedStages S (X+1)≤completedStages S X+1 := by
  classical
  rw [completedStages_succ]
  apply Nat.add_le_add_left
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := (Finset.mem_filter.mp hj).2
  apply Fin.ext
  have hstage : stageCoordinate S.ratios (i.val+1)=stageCoordinate S.ratios (j.val+1) := by omega
  have := (stageCoordinate_strictMono S).injective hstage
  omega

/-- Any actual stage-count change identifies the exact designated digit. -/
theorem completedStages_change_at_stage (S : SubdivisionData) (X : ℕ)
    (hchange : completedStages S X≠completedStages S (X+1)) :
    ∃ i : Fin S.ratios.length, i.val=completedStages S X ∧
      2*stageCoordinate S.ratios (i.val+1)=X+1 := by
  classical
  have hstep := completedStages_unit_step S X
  have hmono : completedStages S X ≤ completedStages S (X+1) := by
    simpa only [Nat.succ_eq_add_one] using completedStages_mono S (Nat.le_succ X)
  have hdiff : completedStages S (X+1)=completedStages S X+1 := by omega
  have hcard : 0<(Finset.univ.filter (fun i : Fin S.ratios.length =>
      2*stageCoordinate S.ratios (i.val+1)=X+1)).card := by
    have h := completedStages_succ S X
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hcard
  have heq := (Finset.mem_filter.mp hi).2
  refine ⟨i,?_,heq⟩
  have hlt : i.val<completedStages S (X+1) :=
    (stage_index_lt_completed_iff S (X+1) i).mpr heq.le
  have hnot : ¬i.val<completedStages S X := by
    intro h
    have hbound := (stage_index_lt_completed_iff S X i).mp h
    omega
  omega

end FractionalDimension.CarrierGeometry