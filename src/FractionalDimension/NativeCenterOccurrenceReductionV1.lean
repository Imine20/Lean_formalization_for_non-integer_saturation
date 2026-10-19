import FractionalDimension.NativeCarrierCenterFibersV1

/-! SOURCE_NOT_COMPILED. This is an intermediate exact occurrence reduction.
The local check-to-raw-vertex multiplicity is explicit, not asserted or assumed for the family.
-/
namespace FractionalDimension.NativeCarrierCenterFibersV1

open CarrierGeometry CarrierRouter TannerPhysicalPlacement Subdivision
open scoped BigOperators
noncomputable section

/-- Composition counts genuine occurrences without identifying equal values. -/
theorem point_fiber_to_quotient_fiber {D H : Type*} [Fintype D] [Fintype H]
    {b : ℕ} (js : List ℕ) (encode : H ≃ DigitWord b js.length) (hb : 0 < b)
    (point : D → RawCarrierVertex H js.prod) (K : ℕ)
    (hK : ∀ p, (finiteFiber point p).card ≤ K) (v : CarrierVertex js encode) :
    (finiteFiber (fun d => rawVertexClass encode (point d)) v).card ≤ b ^ 2 * K := by
  classical
  let S := finiteFiber (rawVertexClass encode) v
  have hsub : finiteFiber (fun d => rawVertexClass encode (point d)) v ⊆
      S.biUnion (finiteFiber point) := by
    intro d hd
    apply Finset.mem_biUnion.mpr
    refine ⟨point d, ?_, (mem_finiteFiber _ _ _).mpr rfl⟩
    exact (mem_finiteFiber _ _ _).mpr ((mem_finiteFiber (fun d => rawVertexClass encode (point d)) v d).mp hd)
  calc
    _ ≤ (S.biUnion (finiteFiber point)).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ S, (finiteFiber point p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, K := Finset.sum_le_sum (fun p _ => hK p)
    _ = S.card * K := by simp
    _ ≤ b ^ 2 * K := Nat.mul_le_mul_right K (raw_vertex_fiber_card_le js encode hb v)

variable {I J U V R ZLoc F : Type*}

/-- The original physical row's genuine pre-quotient check point. -/
def physicalNativeCheckPoint (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (w : PhysicalCheck C S.length) : RawCarrierVertex (IntegralSheet ell S) S.length :=
  match w with
  | .inl x => nativeCheckPoint S ell a b C x.val (by have := x.property; omega)
  | .inr z => nativeCheckPoint S ell a b C z.val (by have := z.property; omega)

/-- This is the actual center map used by the native append-all-pairs presentation. -/
theorem physicalNativeCheckPoint_class (S : SubdivisionData) (ell : ℕ)
    (a : I → IntegralSheet ell S) (b : J → IntegralSheet ell S)
    (C : TannerSquares (Bool × IntegralSheet ell S × U × V)
      (TannerSeed.Face (IntegralSheet ell S) I J) (Bool × IntegralSheet ell S × R × ZLoc) F)
    (w : PhysicalCheck C S.length) :
    rawVertexClass (integralPrefixEncoding ell S.ratios.length)
      (physicalNativeCheckPoint S ell a b C w) = physicalCheckCenter S ell a b C w := by
  cases w <;> rfl

end
end FractionalDimension.NativeCarrierCenterFibersV1
