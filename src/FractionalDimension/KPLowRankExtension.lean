import FractionalDimension.KPLowRankIntersection
import FractionalDimension.KPDecompositionRestriction

namespace FractionalDimension.KPLowRankExtension
open GKDistance KPLowRankIntersection KPDecompositionRestriction
open scoped BigOperators
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Applying a linear map to columns, allowing distinct source and target coordinates. -/
def columns (g : (K → F2) →ₗ[F2] (I → F2)) (x : K → L → F2) : I → L → F2 :=
  fun i j => g (fun k => x k j) i

 theorem columns_span (g : (K → F2) →ₗ[F2] (I → F2)) (x : K → L → F2) :
    colSpan (columns g x) = (colSpan x).map g := by
  simp only [colSpan, Submodule.map_span]
  congr 1
  exact Set.range_comp g (fun j => fun i => x i j)

 theorem columns_rowCode (g : (K → F2) →ₗ[F2] (I → F2))
    (C : Submodule F2 (L → F2)) (x : K → L → F2) (hx : x ∈ rowSpace C) :
    columns g x ∈ rowSpace C := by
  classical
  intro i
  have he (j : L) : (fun k => x k j) = ∑ k : K, x k j • Pi.single k 1 := by
    ext k; simp [Pi.single_apply, mul_ite]
  have hf : columns g x i = ∑ k : K, (g (Pi.single k 1) i) • x k := by
    ext j
    simp only [columns, he j, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _; exact mul_comm _ _
  rw [hf]
  exact C.sum_mem (fun k _ => C.smul_mem _ (hx k))

 theorem columns_rows (g : (K → F2) →ₗ[F2] (I → F2)) (x : K → L → F2) :
    rowSpan (columns g x) ≤ rowSpan x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact columns_rowCode g (rowSpan x) x
    (fun k => Submodule.subset_span ⟨k,rfl⟩) i

 theorem columns_rank (g : (K → F2) →ₗ[F2] (I → F2))
    (hg : Function.Injective g) (x : K → L → F2) :
    Module.finrank F2 (colSpan (columns g x)) = Module.finrank F2 (colSpan x) := by
  rw [columns_span]
  exact ((colSpan x).equivMapOfInjective g hg).finrank_eq.symm

/-- The two-sided matrix extension by the genuine compatible linear sections. -/
def extend (A : Set I) (B : Set J)
    (g : (A → F2) →ₗ[F2] (I → F2)) (h : (B → F2) →ₗ[F2] (J → F2))
    (x : A → B → F2) : I → J → F2 :=
  fun i j => h (columns g x i) j

 theorem extend_restrict (A : Set I) (B : Set J)
    (g : (A → F2) →ₗ[F2] (I → F2)) (h : (B → F2) →ₗ[F2] (J → F2))
    (hg : (restrict A).comp g = LinearMap.id)
    (hh : (restrict B).comp h = LinearMap.id) (x : A → B → F2) :
    ∀ (i : A) (j : B), extend A B g h x i j = x i j := by
  intro i j
  have h1 := congrFun (LinearMap.congr_fun hh (columns g x i)) j
  have h2 := congrFun (LinearMap.congr_fun hg (fun k => x k j)) i
  exact h1.trans h2

 theorem extend_rank (A : Set I) (B : Set J)
    (g : (A → F2) →ₗ[F2] (I → F2)) (h : (B → F2) →ₗ[F2] (J → F2))
    (hg : (restrict A).comp g = LinearMap.id)
    (hh : (restrict B).comp h = LinearMap.id) (x : A → B → F2) :
    Module.finrank F2 (colSpan (extend A B g h x)) = Module.finrank F2 (colSpan x) := by
  classical
  have gi : Function.Injective g := by
    intro u v he
    have hu := LinearMap.congr_fun hg u
    have hv := LinearMap.congr_fun hg v
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hu hv
    rw [← hu, ← hv, he]
  have hi : Function.Injective h := by
    intro u v he
    have hu := LinearMap.congr_fun hh u
    have hv := LinearMap.congr_fun hh v
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hu hv
    rw [← hu, ← hv, he]
  rw [← row_col_dimension]
  change Module.finrank F2 (colSpan (columns h (fun j i => columns g x i j))) = _
  rw [columns_rank h hi]
  change Module.finrank F2 (rowSpan (columns g x)) = _
  rw [row_col_dimension, columns_rank g gi]

/-- All extended rows are spanned by rows on A; all columns by columns on B. -/
 theorem extend_spans (A : Set I) (B : Set J)
    (g : (A → F2) →ₗ[F2] (I → F2)) (h : (B → F2) →ₗ[F2] (J → F2))
    (hg : (restrict A).comp g = LinearMap.id)
    (hh : (restrict B).comp h = LinearMap.id) (x : A → B → F2) :
    rowSpan (extend A B g h x) = Submodule.span F2 (Set.range (fun i : A => extend A B g h x i)) ∧
    colSpan (extend A B g h x) = Submodule.span F2 (Set.range (fun j : B => fun i => extend A B g h x i j)) := by
  classical
  have gr (i : A) : columns g x i = x i := by
    ext j; exact congrFun (LinearMap.congr_fun hg (fun a => x a j)) i
  have hc (j : B) : (fun i => extend A B g h x i j) = g (fun a => x a j) := by
    ext i; exact congrFun (LinearMap.congr_fun hh (columns g x i)) j
  constructor
  · apply le_antisymm
    · change colSpan (columns h (fun j i => columns g x i j)) ≤ _
      rw [columns_span]
      have hm := Submodule.map_mono (f := h) (columns_rows g x)
      apply hm.trans
      simp only [rowSpan, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨v,⟨i,rfl⟩,rfl⟩
      apply Submodule.subset_span
      refine ⟨i, ?_⟩
      change h (columns g x i) = h (x i)
      rw [gr]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.val,rfl⟩
  · apply le_antisymm
    · have ht := columns_rows h (fun j i => columns g x i j)
      change colSpan (extend A B g h x) ≤ colSpan (columns g x) at ht
      apply ht.trans
      rw [columns_span]
      simp only [colSpan, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨v,⟨j,rfl⟩,rfl⟩
      exact Submodule.subset_span ⟨j, hc j⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨j.val,rfl⟩

 theorem extend_sumCode (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (A : Set I) (B : Set J)
    (g : (A → F2) →ₗ[F2] (I → F2)) (h : (B → F2) →ₗ[F2] (J → F2))
    (hg : ∀ v ∈ CA.map (restrict A), g v ∈ CA)
    (hh : ∀ v ∈ CB.map (restrict B), h v ∈ CB)
    (x : A → B → F2)
    (hx : x ∈ colSpace (CA.map (restrict A)) ⊔ rowSpace (CB.map (restrict B))) :
    extend A B g h x ∈ colSpace CA ⊔ rowSpace CB := by
  classical
  obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hx
  have ec : extend A B g h c ∈ colSpace CA := by
    have hc' : columns g c ∈ colSpace CA := fun j => hg _ (hc j)
    have ht := columns_rowCode h CA (fun j i => columns g c i j) hc'
    exact ht
  have er : extend A B g h r ∈ rowSpace CB := by
    have hr' := columns_rowCode g (CB.map (restrict B)) r hr
    exact fun i => hh _ (hr' i)
  have ee : extend A B g h (c + r) = extend A B g h c + extend A B g h r := by
    ext i j
    change h (fun k => g ((fun a => c a k) + (fun a => r a k)) i) j = _
    simp only [map_add, Pi.add_apply]
    change h (columns g c i + columns g r i) j = _
    rw [map_add]; rfl
  rw [← he, ee]
  exact Submodule.add_mem_sup ec er

/-- Exact extension and exact rank preservation, with sections constructed rather than assumed. -/
theorem exists_extension (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (A : Set I) (B : Set J) (x : A → B → F2)
    (hx : x ∈ colSpace (CA.map (restrict A)) ⊔ rowSpace (CB.map (restrict B))) :
    ∃ y ∈ colSpace CA ⊔ rowSpace CB,
      (∀ (i : A) (j : B), y i j = x i j) ∧
      Module.finrank F2 (colSpan y) = Module.finrank F2 (colSpan x) := by
  obtain ⟨g,hg,hgc⟩ := compatible_section CA A
  obtain ⟨h,hh,hhc⟩ := compatible_section CB B
  exact ⟨extend A B g h x, extend_sumCode CA CB A B g h hgc hhc x hx,
    extend_restrict A B g h hg hh x, extend_rank A B g h hg hh x⟩

/-- Restricting rows and columns cannot increase the actual column-span dimension. -/
theorem restriction_rank_le (A : Set I) (B : Set J) (x : I → J → F2) :
    Module.finrank F2 (colSpan (fun i : A => fun j : B => x i j)) ≤
      Module.finrank F2 (colSpan x) := by
  classical
  have hs : colSpan (fun i : A => fun j : B => x i j) ≤ (colSpan x).map (restrict A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨(fun i => x i j),Submodule.subset_span ⟨j.val,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)

end FractionalDimension.KPLowRankExtension
