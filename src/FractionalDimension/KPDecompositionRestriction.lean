import FractionalDimension.KPDecompositionRectangle

namespace FractionalDimension.KPDecompositionRestriction
open GKDistance
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The concrete coordinate restriction linear map. -/
def restrict (A : Set I) : (I → F2) →ₗ[F2] (A → F2) where
  toFun x i := x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Restricting an actual sum-code matrix yields a word in the sum of
restricted codes. No rank or expansion condition is assumed. -/
theorem restrict_sumCode (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (A : Set I) (B : Set J)
    (x : I → J → F2) (hx : x ∈ colSpace CA ⊔ rowSpace CB) :
    (fun (i : A) (j : B) => x i j) ∈
      colSpace (CA.map (restrict A)) ⊔ rowSpace (CB.map (restrict B)) := by
  obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hx
  apply Submodule.mem_sup.mpr
  refine ⟨(fun (i : A) (j : B) => c i j), ?_,
    (fun (i : A) (j : B) => r i j), ?_, ?_⟩
  · intro j; exact ⟨(fun i => c i j), hc j, rfl⟩
  · intro i; exact ⟨r i, hr i, rfl⟩
  · ext i j; exact congrFun (congrFun he i) j

/-- Restriction is surjective on the full coordinate space. -/
theorem restrict_surjective (A : Set I) : Function.Surjective (restrict A) := by
  classical
  intro x
  refine ⟨(fun i => if hi : i ∈ A then x ⟨i,hi⟩ else 0), ?_⟩
  ext i
  simp [restrict, i.property]

/-- Every partial codeword has a genuine full codeword lift, directly from
membership in the image submodule. -/
theorem lift_restricted_codeword (CA : Submodule F2 (I → F2)) (A : Set I)
    (u : A → F2) (hu : u ∈ CA.map (restrict A)) :
    ∃ v ∈ CA, ∀ i : A, v i = u i := by
  obtain ⟨v,hv,he⟩ := hu
  exact ⟨v,hv,fun i => congrFun he i⟩

/-- Every restricted sum-code word has a full sum-code lift. This is a
surjectivity result; rank-preserving extension requires a further argument. -/
theorem lift_restricted_sumCode (CA : Submodule F2 (I → F2))
    (CB : Submodule F2 (J → F2)) (A : Set I) (B : Set J)
    (x : A → B → F2)
    (hx : x ∈ colSpace (CA.map (restrict A)) ⊔ rowSpace (CB.map (restrict B))) :
    ∃ y ∈ colSpace CA ⊔ rowSpace CB, ∀ (i : A) (j : B), y i j = x i j := by
  classical
  obtain ⟨c,hc,r,hr,he⟩ := Submodule.mem_sup.mp hx
  choose u hu hue using fun j => lift_restricted_codeword CA A (fun i => c i j) (hc j)
  choose v hv hve using fun i => lift_restricted_codeword CB B (r i) (hr i)
  let c' : I → J → F2 := fun i j => if hj : j ∈ B then u ⟨j,hj⟩ i else 0
  let r' : I → J → F2 := fun i j => if hi : i ∈ A then v ⟨i,hi⟩ j else 0
  have hc' : c' ∈ colSpace CA := by
    intro j
    by_cases hj : j ∈ B
    · simpa [c', hj] using hu ⟨j,hj⟩
    · simp only [c', hj, dite_false]
      exact CA.zero_mem
  have hr' : r' ∈ rowSpace CB := by
    intro i
    by_cases hi : i ∈ A
    · simpa [r', hi] using hv ⟨i,hi⟩
    · simp only [r', hi, dite_false]
      exact CB.zero_mem
  refine ⟨c' + r', Submodule.add_mem_sup hc' hr', ?_⟩
  intro i j
  have hh := congrFun (congrFun he i) j
  simpa [c', r', i.property, j.property, hue, hve] using hh
/-- Coordinate restriction admits a linear section preserving the restricted
code. This is the code-compatible lifting operator used in KP's extension
argument, proved without selecting an assumed extension certificate. -/
theorem compatible_section (CA : Submodule F2 (I → F2)) (A : Set I) :
    ∃ g : (A → F2) →ₗ[F2] (I → F2),
      (restrict A).comp g = LinearMap.id ∧
      ∀ v ∈ CA.map (restrict A), g v ∈ CA := by
  let D := CA.map (restrict A)
  let f : CA →ₗ[F2] D :=
    { toFun := fun u => ⟨restrict A u.val, ⟨u.val,u.property,rfl⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨u,hu,he⟩ := v.property
    exact ⟨⟨u,hu⟩, Subtype.ext he⟩
  obtain ⟨gC, hgC⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨Q,hQ⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  obtain ⟨g0,hg0⟩ := (restrict A).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (restrict_surjective A))
  let q : (A → F2) →ₗ[F2] (A → F2) := D.subtype.comp Q
  let g : (A → F2) →ₗ[F2] (I → F2) :=
    CA.subtype.comp (gC.comp Q) + g0.comp (LinearMap.id - q)
  have hfc (v : D) : restrict A (gC v).val = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hgC v)
  have hq (v : D) : Q v.val = v := LinearMap.congr_fun hQ v
  refine ⟨g, ?_, ?_⟩
  · ext v i
    have h0 := congrFun (LinearMap.congr_fun hg0 (v - q v)) i
    change restrict A (g0 (v - q v)) i = (v - q v) i at h0
    have h1 := congrFun (hfc (Q v)) i
    change restrict A (gC (Q v)).val i + restrict A (g0 (v - q v)) i = v i
    rw [h0, h1]
    change (Q v).val i + (v i - (Q v).val i) = v i
    abel
  · intro v hv
    have hvq : Q v = (⟨v,hv⟩ : D) := hq ⟨v,hv⟩
    have hvq' : q v = v := congrArg Subtype.val hvq
    change (gC (Q v)).val + g0 (v - q v) ∈ CA
    rw [hvq', sub_self, map_zero, add_zero]
    exact (gC (Q v)).property

end FractionalDimension.KPDecompositionRestriction
