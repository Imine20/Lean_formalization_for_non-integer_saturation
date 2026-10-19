import FractionalDimension.SubdivisionEdgeNeighbors
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Actual middle maps for odd-square subdivision

The X-sector map repeats each original qubit on that qubit and on the data
points of its incident Z-Q chains. The dual Z-sector map uses X-Q chains.
Face-interior data points receive zero. These are explicit linear maps on the
physical gluing quotient, not witnesses assumed in a subdivision interface.
-/

namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

def liftXValue (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2) (v : QSite C L) : F2 :=
  match siteKey C L v.val with
  | .oldQ q => w q
  | .zEdge _ q _ => w q
  | _ => 0

def liftZValue (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2) (v : QSite C L) : F2 :=
  match siteKey C L v.val with
  | .oldQ q => w q
  | .xEdge _ q _ => w q
  | _ => 0

/-- The genuine X-sector middle map on physical qubits. -/
def liftX (C : TannerSquares X Q Z F) (L : ℕ) :
    (Q → F2) →ₗ[F2] (QSite C L → F2) where
  toFun := liftXValue C L
  map_add' u v := by
    funext q
    cases hk : siteKey C L q.val <;> simp [liftXValue, hk]
  map_smul' a u := by
    funext q
    cases hk : siteKey C L q.val <;> simp [liftXValue, hk]

/-- The genuine dual Z-sector middle map. -/
def liftZ (C : TannerSquares X Q Z F) (L : ℕ) :
    (Q → F2) →ₗ[F2] (QSite C L → F2) where
  toFun := liftZValue C L
  map_add' u v := by
    funext q
    cases hk : siteKey C L q.val <;> simp [liftZValue, hk]
  map_smul' a u := by
    funext q
    cases hk : siteKey C L q.val <;> simp [liftZValue, hk]

@[simp] theorem liftX_oldQ (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2) (q : Q) :
    liftX C L w ⟨site C L (.oldQ q), rfl⟩ = w q := rfl

@[simp] theorem liftZ_oldQ (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2) (q : Q) :
    liftZ C L w ⟨site C L (.oldQ q), rfl⟩ = w q := rfl

/-- No original bit is discarded by the middle map. -/
theorem liftX_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (liftX C L) := by
  intro u v h
  funext q
  exact congrFun h ⟨site C L (.oldQ q), rfl⟩

theorem liftZ_injective (C : TannerSquares X Q Z F) (L : ℕ) :
    Function.Injective (liftZ C L) := by
  intro u v h
  funext q
  exact congrFun h ⟨site C L (.oldQ q), rfl⟩

/-- The actual disjoint region receiving one seed bit in the X-sector map. -/
def xLiftRegion (C : TannerSquares X Q Z F) (L : ℕ) (q : Q) : Set (QSite C L) :=
  {v | siteKey C L v.val = .oldQ q ∨ ∃ z t, siteKey C L v.val = .zEdge z q t}

def zLiftRegion (C : TannerSquares X Q Z F) (L : ℕ) (q : Q) : Set (QSite C L) :=
  {v | siteKey C L v.val = .oldQ q ∨ ∃ x t, siteKey C L v.val = .xEdge x q t}

theorem xLiftRegion_label_unique (C : TannerSquares X Q Z F) (L : ℕ)
    (q r : Q) (v : QSite C L) (hq : v ∈ xLiftRegion C L q) (hr : v ∈ xLiftRegion C L r) :
    q = r := by
  rcases hq with hq | ⟨z, t, hq⟩ <;> rcases hr with hr | ⟨z', t', hr⟩
  · exact VertexKey.oldQ.inj (hq.symm.trans hr)
  · cases hq.symm.trans hr
  · cases hq.symm.trans hr
  · exact (VertexKey.zEdge.inj (hq.symm.trans hr)).2.1

theorem zLiftRegion_label_unique (C : TannerSquares X Q Z F) (L : ℕ)
    (q r : Q) (v : QSite C L) (hq : v ∈ zLiftRegion C L q) (hr : v ∈ zLiftRegion C L r) :
    q = r := by
  rcases hq with hq | ⟨x, t, hq⟩ <;> rcases hr with hr | ⟨x', t', hr⟩
  · exact VertexKey.oldQ.inj (hq.symm.trans hr)
  · cases hq.symm.trans hr
  · cases hq.symm.trans hr
  · exact (VertexKey.xEdge.inj (hq.symm.trans hr)).2.1

theorem xLiftRegion_disjoint (C : TannerSquares X Q Z F) (L : ℕ)
    {q r : Q} (h : q ≠ r) : Disjoint (xLiftRegion C L q) (xLiftRegion C L r) :=
  Set.disjoint_left.mpr (fun v hv hr => h (xLiftRegion_label_unique C L q r v hv hr))

theorem zLiftRegion_disjoint (C : TannerSquares X Q Z F) (L : ℕ)
    {q r : Q} (h : q ≠ r) : Disjoint (zLiftRegion C L q) (zLiftRegion C L r) :=
  Set.disjoint_left.mpr (fun v hv hr => h (zLiftRegion_label_unique C L q r v hv hr))

/-- All nonzero coordinates lie in precisely the regions of nonzero seed bits. -/
theorem liftX_nonzero_iff (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2) (v : QSite C L) :
    liftX C L w v ≠ 0 ↔ ∃ q : Q, w q ≠ 0 ∧ v ∈ xLiftRegion C L q := by
  cases hk : siteKey C L v.val <;> simp [liftX, liftXValue, xLiftRegion, hk]

theorem liftZ_nonzero_iff (C : TannerSquares X Q Z F) (L : ℕ) (w : Q → F2) (v : QSite C L) :
    liftZ C L w v ≠ 0 ↔ ∃ q : Q, w q ≠ 0 ∧ v ∈ zLiftRegion C L q := by
  cases hk : siteKey C L v.val <;> simp [liftZ, liftZValue, zLiftRegion, hk]

/-- Every data neighbor of a strict Z interior is outside the X-lift regions. -/
theorem liftX_zero_at_Zinterior_neighbor (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : Q → F2) (f : F) (r : Grid L) (hr : StrictInterior r)
    (hz : gridLevel r.1 r.2 = 2) (v : QSite C L)
    (hv : UnitAdj C L (site C L (.face f r)) v.val) : liftX C L w v = 0 := by
  obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr v.val).mp hv
  obtain ⟨hqu, hqv⟩ := interior_Z_neighbor_lt hodd r q hr hz hrq
  have hk : siteKey C L v.val = faceKey C L f q.1 q.2 := by
    rw [← hq]
    rfl
  change liftXValue C L w v = 0
  unfold liftXValue
  rw [hk]
  unfold faceKey
  simp only [ne_of_lt hqu, ne_of_lt hqv, false_and, and_false, ↓reduceIte]
  split_ifs <;> rfl

/-- The dual statement for strict X interiors and the Z-sector middle map. -/
theorem liftZ_zero_at_Xinterior_neighbor (C : TannerSquares X Q Z F) (L : ℕ)
    (w : Q → F2) (f : F) (r : Grid L) (hr : StrictInterior r)
    (hx : gridLevel r.1 r.2 = 0) (v : QSite C L)
    (hv : UnitAdj C L (site C L (.face f r)) v.val) : liftZ C L w v = 0 := by
  obtain ⟨q, hq, hrq⟩ := (interior_unitAdj_iff C L f r hr v.val).mp hv
  obtain ⟨hqu, hqv⟩ := interior_X_neighbor_positive r q hr hx hrq
  have hk : siteKey C L v.val = faceKey C L f q.1 q.2 := by
    rw [← hq]
    rfl
  change liftZValue C L w v = 0
  unfold liftZValue
  rw [hk]
  unfold faceKey
  simp only [ne_of_gt hqu, ne_of_gt hqv, false_and, and_false, ↓reduceIte]
  split_ifs <;> rfl

section FiniteLift
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- The X middle map has zero syndrome at every physical strict Z interior. -/
theorem liftX_Zinterior_syndrome_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : Q → F2) (z : ZSite C L) (f : F) (r : Grid L)
    (hr : StrictInterior r) (hzr : z.val = site C L (.face f r)) :
    (∑ v : QSite C L, HZsub C L z v * liftX C L w v) = 0 := by
  classical
  have hz : gridLevel r.1 r.2 = 2 := by
    rw [← level_face_site C L hodd f r, ← hzr]
    exact z.property
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : UnitAdj C L z.val v.val
  · have hzero := liftX_zero_at_Zinterior_neighbor C L hodd w f r hr hz v (hzr ▸ hv)
    simp [hzero]
  · simp [HZsub, hv]

/-- The dual Z middle map has zero syndrome at every physical strict X interior. -/
theorem liftZ_Xinterior_syndrome_zero (C : TannerSquares X Q Z F) (L : ℕ)
    (hodd : L % 2 = 1) (w : Q → F2) (x : XSite C L) (f : F) (r : Grid L)
    (hr : StrictInterior r) (hxr : x.val = site C L (.face f r)) :
    (∑ v : QSite C L, HXsub C L x v * liftZ C L w v) = 0 := by
  classical
  have hx : gridLevel r.1 r.2 = 0 := by
    rw [← level_face_site C L hodd f r, ← hxr]
    exact x.property
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : UnitAdj C L x.val v.val
  · have hzero := liftZ_zero_at_Xinterior_neighbor C L w f r hr hx v (hxr ▸ hv)
    simp [hzero]
  · simp [HXsub, hv]

end FiniteLift
end FractionalDimension.Subdivision