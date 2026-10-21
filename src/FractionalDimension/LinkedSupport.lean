import FractionalDimension.EvenPairing
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FractionalDimension.LinkedSupport
open SupportMinimal EvenPairing

abbrev dotForm (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Word n) :=
  dotProductBilin (ZMod 2) (ZMod 2)

abbrev dual {n : ℕ} (C : Submodule (ZMod 2) (Word n)) := (dotForm n).orthogonal C

theorem dotForm_refl (n : ℕ) : (dotForm n).IsRefl := by
  intro u v h
  change dotProduct v u = 0
  change dotProduct u v = 0 at h
  rwa [dotProduct_comm]

theorem dotForm_nondegenerate (n : ℕ) : (dotForm n).Nondegenerate := by
  constructor
  · intro u h
    ext i
    change u i = 0
    have hi := h (Pi.single i 1)
    change dotProduct u (Pi.single i 1) = 0 at hi
    simpa using hi
  · intro u h
    ext i
    change u i = 0
    have hi := h (Pi.single i 1)
    change dotProduct (Pi.single i 1) u = 0 at hi
    simpa using hi

theorem dual_dual {n : ℕ} (C : Submodule (ZMod 2) (Word n)) : dual (dual C) = C :=
  (dotForm n).orthogonal_orthogonal (dotForm_nondegenerate n) (dotForm_refl n) C

/-- Restriction to a coordinate subset, retaining the actual binary values. -/
def restrict {n : ℕ} (u : Word n) (t : Finset (Fin n)) : Word n :=
  fun i => if i ∈ t then u i else 0

theorem support_restrict {n : ℕ} (u : Word n) (t : Finset (Fin n))
    (ht : t ⊆ support u) : support (restrict u t) = t := by
  ext i
  simp only [mem_support, restrict]
  by_cases hi : i ∈ t
  · simp [hi, (mem_support u i).mp (ht hi)]
  · simp [hi]

/-- A set closed under a row's matching has zero restricted dot product. -/
theorem restrict_orthogonal {n : ℕ} (u v : Word n)
    (h : ∑ i, u i * v i = 0) (t : Finset (Fin n))
    (hc : ∀ x : overlap u v, x.val ∈ t → (overlapMate u v h x).val ∈ t) :
    ∑ i, restrict u t i * v i = 0 := by
  classical
  let f : overlap u v → ZMod 2 := fun x => if x.val ∈ t then 1 else 0
  have hm := overlapMate_spec u v h
  have hciff (x : overlap u v) : (overlapMate u v h x).val ∈ t ↔ x.val ∈ t := by
    constructor
    · intro hx
      simpa only [hm.1 x] using hc (overlapMate u v h x) hx
    · exact hc x
  have hsum : ∑ x : overlap u v, f x = 0 := by
    apply Finset.sum_involution (fun x _ => overlapMate u v h x)
    · intro x _
      simp only [f, hciff]
      exact ZModModule.add_self _
    · intro x _ _
      exact hm.2.1 x
    · intro x _; exact Finset.mem_univ _
    · intro x _; exact hm.1 x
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
    (orth : ∀ j, ∑ i, u i * rows j i = 0)
    (t : Finset (Fin n)) (ht : t ⊆ support u) (hne : t.Nonempty)
    (hc : ∀ j (x : overlap u (rows j)), x.val ∈ t →
      (overlapMate u (rows j) (orth j) x).val ∈ t) : t = support u := by
  have hr : restrict u t ∈ dual (dual C) := by
    change ∀ v ∈ dual C, (dotForm n) v (restrict u t) = 0
    rw [← hspan]
    intro v hv
    refine Submodule.span_induction (fun v hv => ?_) ?_ ?_ ?_ hv
    · obtain ⟨j, rfl⟩ := hv
      change dotProduct (rows j) (restrict u t) = 0
      rw [dotProduct_comm]
      exact restrict_orthogonal u (rows j) (orth j) t (hc j)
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

/-- Forget only the second overlap membership proof. -/
def toSupport {n : ℕ} (u v : Word n) (x : overlap u v) : support u :=
  ⟨x.val, (mem_support u x.val).mpr ((mem_overlap u v x.val).mp x.property).1⟩

/-- Union of the named dual-row consecutive matchings on the support. -/
noncomputable def matchingGraph {n : ℕ} {J : Type*} (u : Word n) (rows : J → Word n)
    (orth : ∀ j, ∑ i, u i * rows j i = 0) : SimpleGraph (support u) where
  Adj a b := ∃ j, ∃ x : overlap u (rows j), toSupport u (rows j) x = a ∧
    toSupport u (rows j) (overlapMate u (rows j) (orth j) x) = b
  symm := by
    constructor
    intro a b hab
    obtain ⟨j, x, ha, hb⟩ := hab
    refine ⟨j, overlapMate u (rows j) (orth j) x, hb, ?_⟩
    simpa only [(overlapMate_spec u (rows j) (orth j)).1 x] using ha
  loopless := by
    constructor
    intro a haa
    obtain ⟨j, x, ha, hb⟩ := haa
    apply (overlapMate_spec u (rows j) (orth j)).2.1 x
    apply Subtype.ext
    exact congrArg (fun y : support u => y.val) (hb.trans ha.symm)

/-- Orthogonality of each named generator follows from membership in the dual. -/
theorem rows_orthogonal {n : ℕ} {J : Type*}
    (C : Submodule (ZMod 2) (Word n)) (u : Word n) (hu : u ∈ C)
    (rows : J → Word n) (hspan : Submodule.span (ZMod 2) (Set.range rows) = dual C) :
    ∀ j, ∑ i, u i * rows j i = 0 := by
  intro j
  have hr : rows j ∈ dual C := hspan ▸ Submodule.subset_span (Set.mem_range_self j)
  exact hr u hu

/-- A support-minimal nonzero word has connected union matching graph whenever
its named dual rows span the dual. Orthogonality and overlap parity are derived. -/
theorem linked_support_connected {n : ℕ} {J : Type*}
    (C : Submodule (ZMod 2) (Word n)) (u : Word n) (hu : IsMinimal C u)
    (rows : J → Word n) (hspan : Submodule.span (ZMod 2) (Set.range rows) = dual C) :
    (matchingGraph u rows (rows_orthogonal C u hu.1 rows hspan)).Connected := by
  classical
  let orth := rows_orthogonal C u hu.1 rows hspan
  let G := matchingGraph u rows orth
  have hnonempty : (support u).Nonempty := by
    by_contra h
    apply hu.2.1
    ext i
    change u i = 0
    have hi : i ∉ support u := by simpa only [Finset.not_nonempty_iff_eq_empty.mp h] using
      (Finset.notMem_empty i)
    simpa only [mem_support, not_not] using hi
  letI : Nonempty (support u) := by
    obtain ⟨i, hi⟩ := hnonempty
    exact ⟨⟨i, hi⟩⟩
  refine ⟨?_⟩
  intro a b
  let t := (support u).filter (fun i => ∃ hi : i ∈ support u, G.Reachable a ⟨i, hi⟩)
  have ht : t ⊆ support u := Finset.filter_subset _ _
  have hmem (x : support u) : x.val ∈ t ↔ G.Reachable a x := by
    simp only [t, Finset.mem_filter]
    exact ⟨fun h => by obtain ⟨hi, hr⟩ := h.2; exact hr,
      fun h => ⟨x.property, x.property, h⟩⟩
  have hne : t.Nonempty := ⟨a.val, (hmem a).mpr (SimpleGraph.Reachable.refl a)⟩
  have hc : ∀ j (x : overlap u (rows j)), x.val ∈ t →
      (overlapMate u (rows j) (orth j) x).val ∈ t := by
    intro j x hx
    apply (hmem (toSupport u (rows j) (overlapMate u (rows j) (orth j) x))).mpr
    have hr := (hmem (toSupport u (rows j) x)).mp hx
    have he : G.Adj (toSupport u (rows j) x)
        (toSupport u (rows j) (overlapMate u (rows j) (orth j) x)) := ⟨j, x, rfl, rfl⟩
    exact hr.trans he.reachable
  have heq := closed_subset_eq_support C u hu rows hspan orth t ht hne hc
  exact (hmem b).mp (heq.symm ▸ b.property)

end FractionalDimension.LinkedSupport
