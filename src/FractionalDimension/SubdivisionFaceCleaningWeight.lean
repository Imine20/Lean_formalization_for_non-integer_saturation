import FractionalDimension.SubdivisionGlobalFaceCleaning

/-! Uniform physical weight control for relative face cleaning. -/
namespace FractionalDimension.Subdivision.FaceWeight
open SquareGridCleaning
open scoped Classical

noncomputable def mask {A : Type*} (P : A → Prop) (w : A → F2) (a : A) : F2 :=
  if P a then w a else 0

theorem weight_mask_partition {A : Type*} [Fintype A] (P : A → Prop) (w : A → F2) :
    weight (mask P w) + weight (mask (fun a => ¬ P a) w) = weight w := by
  classical
  unfold weight support
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P a <;> simp [mask, ha]

theorem weight_mask_range {A B : Type*} [Fintype A] [Fintype B]
    (i : A → B) (hi : Function.Injective i) (w : B → F2) :
    weight (fun a => w (i a)) = weight (mask (fun b => b ∈ Set.range i) w) := by
  classical
  unfold weight support
  simp only [Finset.card_filter]
  apply Fintype.sum_of_injective i hi
  · intro b hb
    simp [mask, hb]
  · intro a
    simp [mask]

theorem weight_supported_pullback {A B : Type*} [Fintype A] [Fintype B]
    (i : A → B) (hi : Function.Injective i) (w : B → F2)
    (hw : ∀ b, b ∉ Set.range i → w b = 0) :
    weight w = weight (fun a => w (i a)) := by
  rw [weight_mask_range i hi]
  congr 1
  funext b
  by_cases hb : b ∈ Set.range i
  · simp [mask, hb]
  · simp [mask, hb, hw b hb]

/-- An unchanged complement allows a local injective-coordinate weight estimate
 to control the full physical weight. -/
theorem weight_le_of_pullback_and_complement {A B : Type*} [Fintype A] [Fintype B]
    (i : A → B) (hi : Function.Injective i) (w v : B → F2)
    (hout : ∀ b, b ∉ Set.range i → v b = w b)
    (hin : weight (fun a => v (i a)) ≤ weight (fun a => w (i a))) : weight v ≤ weight w := by
  have he : mask (fun b => ¬ b ∈ Set.range i) v = mask (fun b => ¬ b ∈ Set.range i) w := by
    funext b
    by_cases hb : b ∈ Set.range i
    · simp [mask, hb]
    · simp [mask, hb, hout b hb]
  rw [← weight_mask_partition (fun b => b ∈ Set.range i) v,
    ← weight_mask_partition (fun b => b ∈ Set.range i) w, he,
    ← weight_mask_range i hi v, ← weight_mask_range i hi w]
  exact Nat.add_le_add_right hin _

/-- Endpoint values need not vanish: only the strict interior word must satisfy
 the true relative grid equations. -/
theorem grid_relative_weight_nonincrease {L : ℕ} (hodd : L % 2 = 1)
    (w : Grid L → F2) (hw : Admissible (interiorWord w)) :
    weight (fun q => w q + delta (correction (interiorWord w)) q) ≤ weight w := by
  classical
  have he : (fun q => w q + delta (correction (interiorWord w)) q) =
      fun q => mask (fun q => ¬ StrictInterior q) w q +
        (interiorWord w q + delta (correction (interiorWord w)) q) := by
    funext q
    by_cases hq : StrictInterior q <;> simp [mask, interiorWord, hq]
  rw [he]
  calc
    _ ≤ weight (mask (fun q => ¬ StrictInterior q) w) +
        weight (fun q => interiorWord w q + delta (correction (interiorWord w)) q) :=
      weight_add_le _ _
    _ ≤ weight (mask (fun q => ¬ StrictInterior q) w) + weight (interiorWord w) :=
      Nat.add_le_add_left (weight_cleaned_le_uniform hodd _ hw) _
    _ = weight w := by
      have h : weight (interiorWord w) +
          weight (mask (fun q => ¬ StrictInterior q) w) = weight w :=
        weight_mask_partition StrictInterior w
      simpa only [add_comm] using h

end FractionalDimension.Subdivision.FaceWeight

namespace FractionalDimension.Subdivision
open scoped Classical
variable {X Q Z F : Type*}

abbrev FaceGridData (L : ℕ) := {q : Grid L // gridLevel q.1 q.2 = 1}

def faceDataSite (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (f : F) (q : FaceGridData L) : QSite C L :=
  ⟨site C L (.face f q.val), (level_face_site C L hodd f q.val).trans q.property⟩

theorem faceDataSite_injective (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) : Function.Injective (faceDataSite C L hodd f) := by
  intro q r h
  exact Subtype.ext (face_site_injective C L f (congrArg Subtype.val h))

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] [Fintype Q] [Fintype Z] [Fintype F] in
/-- All grid check coordinates are zero, so the grid weight is exactly the
physical pullback to the face's injective data coordinates. -/
theorem faceQRestriction_weight (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2) :
    SquareGridCleaning.weight (faceQRestriction C L hodd f w) =
      SquareGridCleaning.weight (fun q : FaceGridData L => w (faceDataSite C L hodd f q)) := by
  rw [FaceWeight.weight_supported_pullback (fun q : FaceGridData L => q.val) Subtype.val_injective]
  · congr 1
    funext q
    exact faceQRestriction_eq C L hodd f w _ q.val rfl
  · intro q hq
    have hd : gridLevel q.1 q.2 ≠ 1 := by
      intro hd
      exact hq ⟨⟨q,hd⟩,rfl⟩
    simp [faceQRestriction, hd]

/-- The entire restriction of the changed physical word is the explicit grid
correction, including all old-Q endpoints and shared physical boundary data. -/
theorem relativeFaceXCorrection_restriction (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2) :
    faceQRestriction C L hodd f (fun v => w v +
      ∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x) =
      fun q => faceQRestriction C L hodd f w q +
        SquareGridCleaning.delta (SquareGridCleaning.correction (faceInteriorWord C L hodd f w)) q := by
  funext q
  by_cases hd : gridLevel q.1 q.2 = 1
  · simp only [faceQRestriction, hd, ↓reduceDIte]
    congr 1
    exact faceXPrefixCorrection_boundary_on_face C L hodd f _ _ q rfl
  · simp only [faceQRestriction, hd, ↓reduceDIte, zero_add]
    exact (SquareGridCleaning.delta_correction_nondata _ q hd).symm

/-- The real stabilizer correction of one face never increases total physical
weight, once strict X-edge data are empty and the physical word is a cycle. -/
theorem relativeFaceXCorrection_weight_nonincrease (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (f : F) (w : QSite C L → F2)
    (hw : ∀ z : ZSite C L, (∑ v : QSite C L, HZsub C L z v * w v) = 0)
    (hX : ∀ (e : XEdge C) (t : Fin (L+1)) (hto : (t : ℕ)%2=1),
      0 < (t : ℕ) → (t : ℕ) < L → w (xChainData C L e t hto) = 0) :
    SquareGridCleaning.weight (fun v => w v +
      ∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x) ≤
        SquareGridCleaning.weight w := by
  apply FaceWeight.weight_le_of_pullback_and_complement
    (faceDataSite C L hodd f) (faceDataSite_injective C L hodd f)
  · intro v hv
    have hn : ∀ q : Grid L, site C L (.face f q) ≠ v.val := by
      intro q hq
      have hd : gridLevel q.1 q.2 = 1 := by
        rw [← level_face_site C L hodd f q, hq]
        exact v.property
      exact hv ⟨⟨q,hd⟩,Subtype.ext hq⟩
    rw [relativeFaceXCorrection_outside C L hodd f w v hn, add_zero]
  · have hl := faceQRestriction_weight C L hodd f (fun v => w v +
        ∑ x : XSite C L, HXsub C L x v * relativeFaceXCorrection C L hodd f w x)
    have hr := faceQRestriction_weight C L hodd f w
    rw [← hl, ← hr, relativeFaceXCorrection_restriction]
    exact FaceWeight.grid_relative_weight_nonincrease hodd _
      (faceInteriorWord_admissible C L hodd f w hw hX)

end Finite
end FractionalDimension.Subdivision