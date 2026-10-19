import FractionalDimension.SubdivisionPotentialGrid
import FractionalDimension.SubdivisionActualLinkConsequences
import LLWHCloud_ConeTrace

/-! One actual original-X gauge controls the traces of its entire connected cone. -/
namespace FractionalDimension.Subdivision
open RectangleTrace
open scoped Classical
set_option maxHeartbeats 800000
variable {X Q Z F : Type*}

def evenChainParam (m : ℕ) (k : Fin (m+1)) : Fin (2*m+1+1) :=
  ⟨2*(k : ℕ), by have := k.isLt; omega⟩

theorem faceCheckSite_bottom_val (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (k : Fin (m+1)) :
    (faceCheckSite C m f (k,0)).val =
      site C (2*m+1) (.xEdge ⟨(C.x f,C.q0 f),C.xq0 f⟩ (evenChainParam m k)) := by
  change site C (2*m+1) (.face f (evenChainParam m k,0)) = _
  exact bottom_gluing C (2*m+1) (by omega) f _

theorem faceCheckSite_left_val (C : TannerSquares X Q Z F) (m : ℕ)
    (f : F) (k : Fin (m+1)) :
    (faceCheckSite C m f (0,k)).val =
      site C (2*m+1) (.xEdge ⟨(C.x f,C.q1 f),C.xq1 f⟩ (evenChainParam m k)) := by
  change site C (2*m+1) (.face f (0,evenChainParam m k)) = _
  exact left_gluing C (2*m+1) (by omega) f _

theorem faceCheckPotential_bottom_bottom (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (f g : F) (hx : C.x f = C.x g)
    (hq : C.q0 f = C.q0 g) (k : Fin (m+1)) :
    faceCheckPotential C m f a (k,0) = faceCheckPotential C m g a (k,0) := by
  apply congrArg a
  apply Subtype.ext
  rw [faceCheckSite_bottom_val,faceCheckSite_bottom_val]
  exact congrArg (fun e : XEdge C => site C (2*m+1) (.xEdge e (evenChainParam m k)))
    (Subtype.ext (Prod.ext hx hq))

theorem faceCheckPotential_bottom_left (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (f g : F) (hx : C.x f = C.x g)
    (hq : C.q0 f = C.q1 g) (k : Fin (m+1)) :
    faceCheckPotential C m f a (k,0) = faceCheckPotential C m g a (0,k) := by
  apply congrArg a
  apply Subtype.ext
  rw [faceCheckSite_bottom_val,faceCheckSite_left_val]
  exact congrArg (fun e : XEdge C => site C (2*m+1) (.xEdge e (evenChainParam m k)))
    (Subtype.ext (Prod.ext hx hq))

theorem faceCheckPotential_left_bottom (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (f g : F) (hx : C.x f = C.x g)
    (hq : C.q1 f = C.q0 g) (k : Fin (m+1)) :
    faceCheckPotential C m f a (0,k) = faceCheckPotential C m g a (k,0) := by
  exact (faceCheckPotential_bottom_left C m a g f hx.symm hq.symm k).symm

theorem faceCheckPotential_left_left (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (f g : F) (hx : C.x f = C.x g)
    (hq : C.q1 f = C.q1 g) (k : Fin (m+1)) :
    faceCheckPotential C m f a (0,k) = faceCheckPotential C m g a (0,k) := by
  apply congrArg a
  apply Subtype.ext
  rw [faceCheckSite_left_val,faceCheckSite_left_val]
  exact congrArg (fun e : XEdge C => site C (2*m+1) (.xEdge e (evenChainParam m k)))
    (Subtype.ext (Prod.ext hx hq))

/-- Shared original incidence IDs give entire equal parameterized physical seams. -/
theorem faceCheckPotential_trace4_shared_endpoint (C : TannerSquares X Q Z F) (m : ℕ)
    (a : XSite C (2*m+1) → F2) (f g : F) (hx : C.x f = C.x g)
    (hq : C.q0 f = C.q0 g ∨ C.q0 f = C.q1 g ∨ C.q1 f = C.q0 g ∨ C.q1 f = C.q1 g) :
    ∃ s t : Fin 4, ∀ k : Fin (m+1),
      ConeTrace.trace4 (faceCheckPotential C m f a) (s,k) =
        ConeTrace.trace4 (faceCheckPotential C m g a) (t,k) := by
  rcases hq with hq | hq | hq | hq
  · refine ⟨3,3,?_⟩
    intro k
    simpa [ConeTrace.trace4] using faceCheckPotential_bottom_bottom C m a f g hx hq k
  · refine ⟨3,1,?_⟩
    intro k
    simpa [ConeTrace.trace4] using faceCheckPotential_bottom_left C m a f g hx hq k
  · refine ⟨1,3,?_⟩
    intro k
    simpa [ConeTrace.trace4] using faceCheckPotential_left_bottom C m a f g hx hq k
  · refine ⟨1,1,?_⟩
    intro k
    simpa [ConeTrace.trace4] using faceCheckPotential_left_left C m a f g hx hq k

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] [Fintype Q] [Fintype Z] in
/-- Uniform trace bound on the real face family of one original X-check.
The connected link is the actual original square link, not a replacement graph. -/
theorem actual_Xcone_gauge_trace (C : TannerSquares X Q Z F) (m : ℕ)
    (x : X) (hconn : (xLinkGraph C x).Preconnected) (a : XSite C (2*m+1) → F2) :
    ∃ b : F2,
      (∑ f : {f : F // C.x f = x}, SquareGridCleaning.weight
        (ConeTrace.trace4 (fun p => faceCheckPotential C m f.val a p + b))) ≤
        16*(Fintype.card {f : F // C.x f = x}+1)*
          (∑ f : {f : F // C.x f = x}, SquareGridCleaning.weight
            (gradient (faceCheckPotential C m f.val a))) := by
  obtain ⟨b,_,hb⟩ := ConeTrace.preconnected_shift_bounds (xFaceOverlapGraph C x)
    (xFaceOverlapGraph_preconnected C x hconn) m
    (fun f : {f : F // C.x f = x} => faceCheckPotential C m f.val a) (by
      intro f g hfg
      have hx : C.x f.val = C.x g.val := f.property.trans g.property.symm
      have he : C.q0 f.val = C.q0 g.val ∨ C.q0 f.val = C.q1 g.val ∨
          C.q1 f.val = C.q0 g.val ∨ C.q1 f.val = C.q1 g.val := by
        rcases hfg.2 with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      exact faceCheckPotential_trace4_shared_endpoint C m a f.val g.val hx he)
  exact ⟨b,hb⟩

omit [Fintype Q] [Fintype Z] in
/-- All old-X gauges are chosen from proved cone estimates, and applied by the
actual F2 map on physical X checks. The total trace bound is uniform in m. -/
theorem exists_global_Xcone_gauge_trace (C : TannerSquares X Q Z F) (m : ℕ)
    (hconn : ∀ x : X, (xLinkGraph C x).Preconnected)
    (B : ℕ) (hB : ∀ x : X, Fintype.card {f : F // C.x f = x} ≤ B)
    (a : XSite C (2*m+1) → F2) :
    ∃ b : X → F2,
      (∑ f : F, SquareGridCleaning.weight (ConeTrace.trace4
        (faceCheckPotential C m f (a + liftChecksX C (2*m+1) b)))) ≤
      16*(B+1)*(∑ f : F, SquareGridCleaning.weight (gradient (faceCheckPotential C m f a))) := by
  classical
  choose b hb using fun x : X => actual_Xcone_gauge_trace C m x (hconn x) a
  refine ⟨b, ?_⟩
  let E : F → ℕ := fun f => SquareGridCleaning.weight (gradient (faceCheckPotential C m f a))
  let T : F → ℕ := fun f => SquareGridCleaning.weight
    (ConeTrace.trace4 (faceCheckPotential C m f (a + liftChecksX C (2*m+1) b)))
  have htx (x : X) : (∑ f : {f : F // C.x f = x}, T f.val) ≤
      16*(B+1)*(∑ f : {f : F // C.x f = x}, E f.val) := by
    have hshift (f : {f : F // C.x f = x}) :
        faceCheckPotential C m f.val (a + liftChecksX C (2*m+1) b) =
          fun p => faceCheckPotential C m f.val a p + b x := by
      rw [faceCheckPotential_gauge, f.property]
    calc
      _ = ∑ f : {f : F // C.x f = x}, SquareGridCleaning.weight
          (ConeTrace.trace4 (fun p => faceCheckPotential C m f.val a p + b x)) := by
        apply Finset.sum_congr rfl
        intro f _
        change SquareGridCleaning.weight (ConeTrace.trace4
          (faceCheckPotential C m f.val (a + liftChecksX C (2*m+1) b))) = _
        rw [hshift f]
      _ ≤ _ := (hb x).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (hB x) 1)))
  change (∑ f : F, T f) ≤ 16*(B+1)*(∑ f : F, E f)
  calc
    _ = ∑ x : X, ∑ f : {f : F // C.x f = x}, T f.val :=
      (Fintype.sum_fiberwise C.x T).symm
    _ ≤ ∑ x : X, 16*(B+1)*(∑ f : {f : F // C.x f = x}, E f.val) :=
      Finset.sum_le_sum (fun x _ => htx x)
    _ = 16*(B+1)*(∑ x : X, ∑ f : {f : F // C.x f = x}, E f.val) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := congrArg (fun n : ℕ => 16*(B+1)*n) (Fintype.sum_fiberwise C.x E)

end Finite
end FractionalDimension.Subdivision