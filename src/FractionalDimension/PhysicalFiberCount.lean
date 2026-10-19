import FractionalDimension.PhysicalFiberConstraints

/-!
# Uniform actual physical carrier-fiber counting

For each pair of original generator occurrence labels, the group sheet is
fixed by the inverse genuine router. The remaining named-square count and
at most two affine preimages bound the physical fiber independently of the
group order and subdivision size. The actual pairing supplies the square bound.
-/

namespace FractionalDimension.TannerPhysicalPlacement

open CarrierGeometry CarrierRouter TannerPlacement Subdivision

noncomputable def finiteFiber {V W : Type*} [Fintype V] (f : V → W) (w : W) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => f v=w)

@[simp] theorem mem_finiteFiber {V W : Type*} [Fintype V] (f : V → W) (w : W) (v : V) :
    v ∈ finiteFiber f w ↔ f v=w := by
  classical
  simp [finiteFiber]

theorem finiteFiber_card_le_of_surjective {A B D : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Surjective f) (g : B → D) (d : D) :
    (finiteFiber g d).card ≤ (finiteFiber (fun a => g (f a)) d).card := by
  classical
  have hsub : finiteFiber g d ⊆ (finiteFiber (fun a => g (f a)) d).image f := by
    intro b hb
    obtain ⟨a,ha⟩ := hf b
    apply Finset.mem_image.mpr
    refine ⟨a,?_,ha⟩
    apply (mem_finiteFiber _ _ _).mpr
    rw [ha]
    exact (mem_finiteFiber _ _ _).mp hb
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

noncomputable def incidentSquares {X Q Z F : Type*} [Fintype F]
    (C : TannerSquares X Q Z F) (old : Q) : Finset F := by
  classical
  exact Finset.univ.filter (fun f => C.q0 f=old ∨ C.q1 f=old)


@[simp] theorem mem_incidentSquares {X Q Z F : Type*} [Fintype F]
    (C : TannerSquares X Q Z F) (old : Q) (f : F) :
    f ∈ incidentSquares C old ↔ C.q0 f=old ∨ C.q1 f=old := by
  classical
  simp [incidentSquares]

@[simp] theorem mem_affinePreimage (side : Side) (L : ℕ) (target : ℕ × ℕ) (p : Grid L) :
    p ∈ affinePreimage side L target ↔ affine side L p.1.val p.2.val=target := by
  classical
  simp [affinePreimage]
variable {I J U V R ZLoc F : Type*}

/-- The actual named mixed-parity face representatives have uniformly bounded
placement fibers; only the proved finite occurrence count is needed. -/
theorem facePlacement_fiber_card_le [Fintype I] [Fintype J] [Fintype F]
    (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (hodd : S.length%2=1) (N : ℕ)
    (hcount : ∀ old, (incidentSquares C old).card≤N)
    (target : Cell (IntegralSheet ell S) S.length) :
    (finiteFiber (fun fp : F × DataGrid S.length =>
      qubitPlacement S ell a b C (faceDataMap C S.length hodd fp)) target).card ≤
        2*N*Fintype.card I*Fintype.card J := by
  classical
  let P := finiteFiber (fun fp : F × DataGrid S.length =>
    qubitPlacement S ell a b C (faceDataMap C S.length hodd fp)) target
  let A (ij : I × J) := incidentSquares C (targetFace S ell a b target ij.1 ij.2)
  let B (ij : I × J) (f : A ij) := affinePreimage
    (sideOfChecks (C.x f.val).1 (C.z f.val).1) S.length (cellCenter target)
  let T := Σ ij : I × J, Σ f : A ij, B ij f
  let lift : P → T := fun r => by
    have hmem : qubitPlacement S ell a b C (faceDataMap C S.length hodd r.val)=target :=
      (mem_finiteFiber (fun fp : F × DataGrid S.length =>
        qubitPlacement S ell a b C (faceDataMap C S.length hodd fp)) target r.val).mp r.property
    have hcon := facePlacement_fiber_constraints S ell a b C hodd r.val.1 r.val.2 target hmem
    let old := chosenFace C r.val.1 r.val.2.val.1.val r.val.2.val.2.val
    have hinc : C.q0 r.val.1=old ∨ C.q1 r.val.1=old := by
      dsimp [old,chosenFace]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hcandidate : old=targetFace S ell a b target old.2.1 old.2.2 := hcon.2
    rw [hcandidate] at hinc
    refine ⟨(old.2.1,old.2.2),⟨⟨r.val.1,?_⟩,⟨r.val.2.val,?_⟩⟩⟩
    · exact (mem_incidentSquares C _ _).mpr hinc
    · exact (mem_affinePreimage _ _ _ _).mpr hcon.1
  have hinj : Function.Injective lift := by
    intro r s heq
    have hf := congrArg (fun t : T => t.2.1.val) heq
    have hp := congrArg (fun t : T => t.2.2.val) heq
    change r.val.1=s.val.1 at hf
    change r.val.2.val=s.val.2.val at hp
    apply Subtype.ext
    exact Prod.ext hf (Subtype.ext hp)
  have hc : P.card ≤ Fintype.card T := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift hinj
  have hinner (ij : I × J) : (∑ f : A ij, (B ij f).card) ≤ 2*N := by
    calc
      _ ≤ ∑ _f : A ij, 2 := Finset.sum_le_sum (fun f _ => affinePreimage_card_le_two _ _ _)
      _ = 2*(A ij).card := by simp [Nat.mul_comm]
      _ ≤ 2*N := Nat.mul_le_mul_left 2 (hcount _)
  have hT : Fintype.card T ≤ 2*N*Fintype.card I*Fintype.card J := by
    calc
      _ = ∑ ij : I × J, ∑ f : A ij, (B ij f).card := by
        simp only [T,Fintype.card_sigma,Fintype.card_coe]
      _ ≤ ∑ _ij : I × J, 2*N := Finset.sum_le_sum (fun ij _ => hinner ij)
      _ = _ := by simp [Fintype.card_prod]; ring
  exact hc.trans hT

/-- The actual physical quotient has no more fiber points than its actual
face-grid representatives. This discharges a genuine physical, not padded,
uniform carrier-fiber bound once the exact pairing count is inserted. -/
theorem physicalPlacement_fiber_card_le [Fintype I] [Fintype J]
    [Fintype U] [Fintype V] [Fintype R] [Fintype ZLoc] [Fintype F]
    (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (hodd : S.length%2=1) (N : ℕ)
    (hcount : ∀ old, (incidentSquares C old).card≤N)
    (hOld : ∀ old, ∃ f, C.q0 f=old ∨ C.q1 f=old) (hEdge : FaceEdgeCovered C)
    (target : Cell (IntegralSheet ell S) S.length) :
    (finiteFiber (qubitPlacement S ell a b C) target).card ≤
      2*N*Fintype.card I*Fintype.card J := by
  have hrep := faceDataMap_surjective C S.length hodd hOld hEdge
  exact (finiteFiber_card_le_of_surjective (faceDataMap C S.length hodd) hrep
    (qubitPlacement S ell a b C) target).trans
      (facePlacement_fiber_card_le S ell a b C hodd N hcount target)

end FractionalDimension.TannerPhysicalPlacement

#print axioms FractionalDimension.TannerPhysicalPlacement.finiteFiber_card_le_of_surjective
#print axioms FractionalDimension.TannerPhysicalPlacement.facePlacement_fiber_card_le
#print axioms FractionalDimension.TannerPhysicalPlacement.physicalPlacement_fiber_card_le