import FractionalDimension.LinkedSupport

namespace FractionalDimension.LinkedSupportGeneralPairing
open SupportMinimal EvenPairing LinkedSupport

theorem binary_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A set closed under a row's matching has zero restricted dot product. -/
theorem restrict_orthogonal {n : ℕ} (u v : Word n)
    (mate : overlap u v → overlap u v)
    (hinv : ∀ x, mate (mate x) = x) (hfree : ∀ x, mate x ≠ x) (t : Finset (Fin n))
    (hc : ∀ x : overlap u v, x.val ∈ t → (mate x).val ∈ t) :
    ∑ i, restrict u t i * v i = 0 := by
  classical
  let f : overlap u v → ZMod 2 := fun x => if x.val ∈ t then 1 else 0
  have hciff (x : overlap u v) : (mate x).val ∈ t ↔ x.val ∈ t := by
    constructor
    · intro hx
      simpa only [hinv x] using hc (mate x) hx
    · exact hc x
  have hsum : ∑ x : overlap u v, f x = 0 := by
    apply Finset.sum_involution (fun x _ => mate x)
    · intro x _
      simp only [f, hciff]
      exact ZModModule.add_self _
    · intro x _ _
      exact hfree x
    · intro x _; exact Finset.mem_univ _
    · intro x _; exact hinv x
  have heq : (∑ i, restrict u t i * v i) = ∑ x : overlap u v, f x := by
    simp only [f]
    rw [Finset.sum_coe_sort (overlap u v) (fun i => (if i ∈ t then 1 else 0 : ZMod 2))]
    rw [overlap, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [restrict]
    by_cases ht : i ∈ t <;> by_cases hu : u i = 0 <;> by_cases hv : v i = 0 <;>
      simp [ht, hu, hv, binary_mul]
  rw [heq, hsum]

/-- Minimality rules out every nonempty proper set closed under all named matchings.
The rows are an arbitrary family spanning the actual dual code. -/
theorem closed_subset_eq_support {n : ℕ} {J : Type*}
    (C : Submodule (ZMod 2) (Word n)) (u : Word n) (hu : IsMinimal C u)
    (rows : J → Word n) (hspan : Submodule.span (ZMod 2) (Set.range rows) = dual C)
    (mate : ∀ j, overlap u (rows j) → overlap u (rows j))
    (hinv : ∀ j x, mate j (mate j x) = x)
    (hfree : ∀ j x, mate j x ≠ x)
    (t : Finset (Fin n)) (ht : t ⊆ support u) (hne : t.Nonempty)
    (hc : ∀ j (x : overlap u (rows j)), x.val ∈ t →
      (mate j x).val ∈ t) : t = support u := by
  have hr : restrict u t ∈ dual (dual C) := by
    change ∀ v ∈ dual C, (dotForm n) v (restrict u t) = 0
    rw [← hspan]
    intro v hv
    refine Submodule.span_induction (fun v hv => ?_) ?_ ?_ ?_ hv
    · obtain ⟨j, rfl⟩ := hv
      change dotProduct (rows j) (restrict u t) = 0
      rw [dotProduct_comm]
      exact restrict_orthogonal u (rows j) (mate j) (hinv j) (hfree j) t (hc j)
    · simp only [map_zero, LinearMap.zero_apply]
    · intro a b _ _ ha hb
      change (dotForm n) (a + b) (restrict u t) = 0
      rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    · intro a b _ hb
      change (dotForm n) (a • b) (restrict u t) = 0
      rw [map_smul, LinearMap.smul_apply, hb, smul_zero]
  rw [dual_dual] at hr
  have hs := support_restrict u t ht
  have hr0 : restrict u t ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := hne
    have hi' : i ∈ support (restrict u t) := hs.symm ▸ hi
    simp [hz, support] at hi'
  by_contra hne'
  exact hu.2.2 (restrict u t) hr hr0 (by rw [hs]; exact Finset.ssubset_iff_subset_ne.mpr ⟨ht, hne'⟩)


/-- Dual spanning and support minimality turn restricted orthogonality into rigidity. -/
theorem orthogonal_subset_eq_support {n : ℕ} {J : Type*}
    (C : Submodule (ZMod 2) (Word n)) (u : Word n) (hu : IsMinimal C u)
    (rows : J → Word n) (hspan : Submodule.span (ZMod 2) (Set.range rows) = dual C)
    (t : Finset (Fin n)) (ht : t ⊆ support u) (hne : t.Nonempty)
    (horth : ∀ j, ∑ i, restrict u t i * rows j i = 0) : t = support u := by
  have hr : restrict u t ∈ dual (dual C) := by
    change ∀ v ∈ dual C, (dotForm n) v (restrict u t) = 0
    rw [← hspan]
    intro v hv
    refine Submodule.span_induction (fun v hv => ?_) ?_ ?_ ?_ hv
    · obtain ⟨j, rfl⟩ := hv
      change dotProduct (rows j) (restrict u t) = 0
      rw [dotProduct_comm]
      exact horth j
    · simp only [map_zero, LinearMap.zero_apply]
    · intro a b _ _ ha hb
      change (dotForm n) (a + b) (restrict u t) = 0
      rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    · intro a b _ hb
      change (dotForm n) (a • b) (restrict u t) = 0
      rw [map_smul, LinearMap.smul_apply, hb, smul_zero]
  rw [dual_dual] at hr
  have hs := support_restrict u t ht
  have hr0 : restrict u t ≠ 0 := by
    intro hz
    obtain ⟨i, hi⟩ := hne
    have hi' : i ∈ support (restrict u t) := hs.symm ▸ hi
    simp [hz, support] at hi'
  by_contra hne'
  exact hu.2.2 (restrict u t) hr hr0 (by rw [hs]; exact Finset.ssubset_iff_subset_ne.mpr ⟨ht, hne'⟩)

/-- A binary weight orthogonal to every dual row is constant on minimal support. -/
theorem minimal_weight_constant {n : ℕ} {J : Type*}
    (C : Submodule (ZMod 2) (Word n)) (u : Word n) (hu : IsMinimal C u)
    (rows : J → Word n) (hspan : Submodule.span (ZMod 2) (Set.range rows) = dual C)
    (w : Word n) (horth : ∀ j, ∑ i, (w i * u i) * rows j i = 0)
    (a b : Fin n) (ha : u a = 1) (hb : u b = 1) : w a = w b := by
  classical
  by_contra hab
  have rigidity (w : Word n) (hw : ∀ j, ∑ i, (w i * u i) * rows j i = 0)
      (a b : Fin n) (ha : u a = 1) (hb : u b = 1) (hwa : w a = 1) : w b = 1 := by
    let t := (support u).filter (fun i => w i = 1)
    have ht : t ⊆ support u := Finset.filter_subset _ _
    have hne : t.Nonempty := ⟨a, by simp [t, ha, hwa]⟩
    have heq : restrict u t = fun i => w i * u i := by
      funext i
      rcases binary_cases (w i) with h | h
      · simp [restrict, t, h]
      · by_cases hui : u i = 0 <;> simp [restrict, t, h, hui]
    have hs := orthogonal_subset_eq_support C u hu rows hspan t ht hne (by
      intro j; rw [heq]; exact hw j)
    have hbt : b ∈ t := hs.symm ▸ (by simp [hb])
    exact (Finset.mem_filter.mp hbt).2
  rcases binary_cases (w a) with hwa | hwa
  · have hw' : ∀ j, ∑ i, ((1 - w i) * u i) * rows j i = 0 := by
      intro j
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
      rw [rows_orthogonal C u hu.1 rows hspan j, horth j, sub_self]
    have h := rigidity (fun i => 1 - w i) hw' a b ha hb (by simp [hwa])
    have hwb : w b = 0 := by linear_combination -h
    exact hab (hwa.trans hwb.symm)
  · exact hab (hwa.trans (rigidity w horth a b ha hb hwa).symm)

end FractionalDimension.LinkedSupportGeneralPairing
