import FractionalDimension.GKActual
namespace FractionalDimension.GKDistance
open scoped BigOperators
open TannerSeed
section
variable {G I J : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J]

/-- A general tensor word, embedded at either actual X-check corner. -/
def liftX (a : I → G) (b : J → G) (invI : I ≃ I) (invJ : J ≃ J)
    (corner : Bool) (h : G) (t : I → J → F2) (f : Face G I J) : F2 :=
  if corner then
    if h = a f.2.1 * f.1 * b f.2.2 then t (invI f.2.1) (invJ f.2.2) else 0
  else if h = f.1 then t f.2.1 f.2.2 else 0

noncomputable def patchXLinear (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (corner : Bool) (h : G) :
    (I → J → F2) →ₗ[F2] Pauli (Fintype.card (Face G I J)) where
  toFun t := (faceVector (liftX a b invI invJ corner h t),0)
  map_add' x y := by
    apply Prod.ext
    · funext q
      change faceVector (liftX a b invI invJ corner h (x+y)) q =
        faceVector (liftX a b invI invJ corner h x) q + faceVector (liftX a b invI invJ corner h y) q
      simp only [faceVector, liftX, Pi.add_apply]
      split_ifs <;> simp
    · rfl
  map_smul' k x := by
    apply Prod.ext
    · funext q
      change faceVector (liftX a b invI invJ corner h (k • x)) q =
        k * faceVector (liftX a b invI invJ corner h x) q
      simp only [faceVector, liftX, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    · simp

/-- Every local tensor change is an actual stabilizer, even with nonabelian G
and arbitrary occurrence inversions. This is not assumed as correctability. -/
theorem patchX_mem_stabilizer (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (corner : Bool) (h : G)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (t : I → J → F2) (ht : t ∈ tensorCode CA CB) :
    patchXLinear a b invI invJ corner h t ∈
      (subspaceSeed a b invI invJ CA CB).stabilizer := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨u,hu,v,hv,rfl⟩ := ht
    have he : patchXLinear a b invI invJ corner h (fun i j => u i * v j) =
        generator a b invI invJ (fun u : CA => u.val) (fun v : CB => v.val)
        (fun r : binaryDual CA => r.val) (fun z : binaryDual CB => z.val)
        (Sum.inl (corner,h,⟨u,hu⟩,⟨v,hv⟩)) := by
      cases corner <;> rfl
    rw [he]
    exact Submodule.subset_span ⟨Sum.inl (corner,h,⟨u,hu⟩,⟨v,hv⟩),rfl⟩
  | zero => simpa using (subspaceSeed a b invI invJ CA CB).stabilizer.zero_mem
  | add x y _ _ hx hy =>
    simpa only [map_add] using (subspaceSeed a b invI invJ CA CB).stabilizer.add_mem hx hy
  | smul k x _ hx =>
    simpa only [map_smul] using (subspaceSeed a b invI invJ CA CB).stabilizer.smul_mem k hx

/-- The tensor transfer between two local decompositions is an allowed
actual-seed X stabilizer move. -/
theorem decomposition_transfer_is_stabilizer (a : I → G) (b : J → G)
    (invI : I ≃ I) (invJ : J ≃ J) (corner : Bool) (h : G)
    (CA : Submodule F2 (I → F2)) (CB : Submodule F2 (J → F2))
    (c r c' r' : I → J → F2)
    (hc : c ∈ colSpace CA) (hr : r ∈ rowSpace CB)
    (hc' : c' ∈ colSpace CA) (hr' : r' ∈ rowSpace CB)
    (he : c + r = c' + r') :
    ∃ t ∈ tensorCode CA CB, c' = c + t ∧ r' = r - t ∧
      patchXLinear a b invI invJ corner h t ∈
        (subspaceSeed a b invI invJ CA CB).stabilizer := by
  obtain ⟨t,ht,hc0,hr0⟩ := decomposition_transfer c r c' r' hc hr hc' hr' he
  rw [← tensor_eq_intersection] at ht
  exact ⟨t,ht,hc0,hr0,patchX_mem_stabilizer a b invI invJ corner h CA CB t ht⟩
end
end FractionalDimension.GKDistance
