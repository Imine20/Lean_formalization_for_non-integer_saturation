import LLWHCloud_RectangleTrace

namespace FractionalDimension.RectangleTrace
open Subdivision SquareGridCleaning
open scoped BigOperators Classical

/-- The even-even check coordinates in the original odd-sided face grid. -/
def checkEmbed (m : ℕ) (p : CheckGrid m) : Grid (2*m+1) :=
  (⟨2*p.1.val, by have := p.1.isLt; omega⟩,
   ⟨2*p.2.val, by have := p.2.isLt; omega⟩)

theorem checkEmbed_injective (m : ℕ) : Function.Injective (checkEmbed m) := by
  intro p q he
  have h0 := congrArg (fun r => r.1.val) he
  have h1 := congrArg (fun r => r.2.val) he
  apply Prod.ext <;> apply Fin.ext
  · change 2*p.1.val = 2*q.1.val at h0; omega
  · change 2*p.2.val = 2*q.2.val at h1; omega

@[simp] theorem checkEmbed_level (m : ℕ) (p : CheckGrid m) :
    gridLevel (checkEmbed m p).1 (checkEmbed m p).2 = 0 := by
  apply (gridLevel_zero_iff _ _).mpr
  simp [checkEmbed]

/-- Extend a check function by zero on every grid coordinate of other level. -/
def gridCoefficient {m : ℕ} (h : CheckGrid m → F2) (q : Grid (2*m+1)) : F2 :=
  if gridLevel q.1 q.2 = 0 then
    h (⟨q.1.val/2, by have := q.1.isLt; omega⟩,
       ⟨q.2.val/2, by have := q.2.isLt; omega⟩)
  else 0

@[simp] theorem gridCoefficient_embed {m : ℕ} (h : CheckGrid m → F2) (p : CheckGrid m) :
    gridCoefficient h (checkEmbed m p) = h p := by
  simp [gridCoefficient, checkEmbed, gridLevel]

theorem gridCoefficient_other {m : ℕ} (h : CheckGrid m → F2)
    (q : Grid (2*m+1)) (hq : gridLevel q.1 q.2 ≠ 0) : gridCoefficient h q = 0 := by
  simp [gridCoefficient, hq]

/-- The mixed coordinate between two horizontally adjacent even-even checks. -/
def mixedH {m : ℕ} (e : Fin m × Fin (m+1)) : Grid (2*m+1) :=
  (⟨2*e.1.val+1, by have := e.1.isLt; omega⟩,
   ⟨2*e.2.val, by have := e.2.isLt; omega⟩)
def mixedV {m : ℕ} (e : Fin (m+1) × Fin m) : Grid (2*m+1) :=
  (⟨2*e.1.val, by have := e.1.isLt; omega⟩,
   ⟨2*e.2.val+1, by have := e.2.isLt; omega⟩)

/-- These are distinct outward coordinates even at the double-counted corner. -/
def boundaryH {m : ℕ} (j : Fin (m+1)) : Grid (2*m+1) :=
  (Fin.last (2*m+1), ⟨2*j.val, by have := j.isLt; omega⟩)
def boundaryV {m : ℕ} (i : Fin (m+1)) : Grid (2*m+1) :=
  (⟨2*i.val, by have := i.isLt; omega⟩, Fin.last (2*m+1))

lemma horizontal_neighbors {m : ℕ} (e : Fin m × Fin (m+1)) (p : Grid (2*m+1))
    (hp : gridLevel p.1 p.2 = 0) (ha : gridAdj p (mixedH e)) :
    p = checkEmbed m (e.1.castSucc,e.2) ∨ p = checkEmbed m (e.1.succ,e.2) := by
  have hv := (gridLevel_zero_iff _ _).mp hp
  simp only [gridAdj, near, mixedH, Fin.ext_iff] at ha
  simp only [checkEmbed, Prod.ext_iff, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ]
  omega

lemma vertical_neighbors {m : ℕ} (e : Fin (m+1) × Fin m) (p : Grid (2*m+1))
    (hp : gridLevel p.1 p.2 = 0) (ha : gridAdj p (mixedV e)) :
    p = checkEmbed m (e.1,e.2.castSucc) ∨ p = checkEmbed m (e.1,e.2.succ) := by
  have hv := (gridLevel_zero_iff _ _).mp hp
  simp only [gridAdj, near, mixedV, Fin.ext_iff] at ha
  simp only [checkEmbed, Prod.ext_iff, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ]
  omega

/-- Actual frozen delta, evaluated at each internal horizontal mixed datum. -/
theorem delta_horizontal {m : ℕ} (h : CheckGrid m → F2) (e : Fin m × Fin (m+1)) :
    delta (gridCoefficient h) (mixedH e) = horizontal h e := by
  classical
  unfold delta
  rw [Finset.sum_eq_add (checkEmbed m (e.1.castSucc,e.2))
    (checkEmbed m (e.1.succ,e.2))]
  · have ha : gridAdj (checkEmbed m (e.1.castSucc,e.2)) (mixedH e) := by
      simp [gridAdj, near, checkEmbed, mixedH]
    have hb : gridAdj (checkEmbed m (e.1.succ,e.2)) (mixedH e) := by
      simp [gridAdj, near, checkEmbed, mixedH]
      omega
    simp only [ha, hb, ↓reduceIte, gridCoefficient_embed, horizontal]
  · intro he
    have he' := checkEmbed_injective m he
    have hv := congrArg (fun p => p.1.val) he'
    simp only [Fin.coe_castSucc, Fin.val_succ] at hv
    omega
  · intro p _ hp
    by_cases ha : gridAdj p (mixedH e)
    · simp only [ha, ↓reduceIte]
      by_cases hz : gridLevel p.1 p.2 = 0
      · rcases horizontal_neighbors e p hz ha with h0 | h1
        · exact False.elim (hp.1 h0)
        · exact False.elim (hp.2 h1)
      · exact gridCoefficient_other h p hz
    · simp [ha]
  · simp
  · simp

/-- Actual frozen delta, evaluated at each internal vertical mixed datum. -/
theorem delta_vertical {m : ℕ} (h : CheckGrid m → F2) (e : Fin (m+1) × Fin m) :
    delta (gridCoefficient h) (mixedV e) = vertical h e := by
  classical
  unfold delta
  rw [Finset.sum_eq_add (checkEmbed m (e.1,e.2.castSucc))
    (checkEmbed m (e.1,e.2.succ))]
  · have ha : gridAdj (checkEmbed m (e.1,e.2.castSucc)) (mixedV e) := by
      simp [gridAdj, near, checkEmbed, mixedV]
    have hb : gridAdj (checkEmbed m (e.1,e.2.succ)) (mixedV e) := by
      simp [gridAdj, near, checkEmbed, mixedV]
      omega
    simp only [ha, hb, ↓reduceIte, gridCoefficient_embed, vertical]
  · intro he
    have he' := checkEmbed_injective m he
    have hv := congrArg (fun p => p.2.val) he'
    simp only [Fin.coe_castSucc, Fin.val_succ] at hv
    omega
  · intro p _ hp
    by_cases ha : gridAdj p (mixedV e)
    · simp only [ha, ↓reduceIte]
      by_cases hz : gridLevel p.1 p.2 = 0
      · rcases vertical_neighbors e p hz ha with h0 | h1
        · exact False.elim (hp.1 h0)
        · exact False.elim (hp.2 h1)
      · exact gridCoefficient_other h p hz
    · simp [ha]
  · simp
  · simp

lemma boundaryH_neighbor {m : ℕ} (j : Fin (m+1)) (p : Grid (2*m+1))
    (hp : gridLevel p.1 p.2 = 0) (ha : gridAdj p (boundaryH j)) :
    p = checkEmbed m (Fin.last m,j) := by
  have hv := (gridLevel_zero_iff _ _).mp hp
  have h0 := p.1.isLt
  have h1 := p.2.isLt
  simp only [gridAdj, near, boundaryH, Fin.val_last, Fin.ext_iff] at ha
  simp only [checkEmbed, Prod.ext_iff, Fin.ext_iff, Fin.val_last]
  omega

lemma boundaryV_neighbor {m : ℕ} (i : Fin (m+1)) (p : Grid (2*m+1))
    (hp : gridLevel p.1 p.2 = 0) (ha : gridAdj p (boundaryV i)) :
    p = checkEmbed m (i,Fin.last m) := by
  have hv := (gridLevel_zero_iff _ _).mp hp
  have h0 := p.1.isLt
  have h1 := p.2.isLt
  simp only [gridAdj, near, boundaryV, Fin.val_last, Fin.ext_iff] at ha
  simp only [checkEmbed, Prod.ext_iff, Fin.ext_iff, Fin.val_last]
  omega

/-- One outward physical mixed coordinate on this face, not a global row sum. -/
theorem delta_boundaryH {m : ℕ} (h : CheckGrid m → F2) (j : Fin (m+1)) :
    delta (gridCoefficient h) (boundaryH j) = h (Fin.last m,j) := by
  classical
  unfold delta
  rw [Finset.sum_eq_single (checkEmbed m (Fin.last m,j))]
  · have ha : gridAdj (checkEmbed m (Fin.last m,j)) (boundaryH j) := by
      simp [gridAdj, near, checkEmbed, boundaryH]
    simp [ha]
  · intro p _ hp
    by_cases ha : gridAdj p (boundaryH j)
    · simp only [ha, ↓reduceIte]
      by_cases hz : gridLevel p.1 p.2 = 0
      · exact False.elim (hp (boundaryH_neighbor j p hz ha))
      · exact gridCoefficient_other h p hz
    · simp [ha]
  · simp

/-- The other outward mixed coordinate; the corner check contributes here too. -/
theorem delta_boundaryV {m : ℕ} (h : CheckGrid m → F2) (i : Fin (m+1)) :
    delta (gridCoefficient h) (boundaryV i) = h (i,Fin.last m) := by
  classical
  unfold delta
  rw [Finset.sum_eq_single (checkEmbed m (i,Fin.last m))]
  · have ha : gridAdj (checkEmbed m (i,Fin.last m)) (boundaryV i) := by
      simp [gridAdj, near, checkEmbed, boundaryV]
    simp [ha]
  · intro p _ hp
    by_cases ha : gridAdj p (boundaryV i)
    · simp only [ha, ↓reduceIte]
      by_cases hz : gridLevel p.1 p.2 = 0
      · exact False.elim (hp (boundaryV_neighbor i p hz ha))
      · exact gridCoefficient_other h p hz
    · simp [ha]
  · simp

def mixed {m : ℕ} : Edge m → Grid (2*m+1) := Sum.elim mixedH mixedV
def boundary {m : ℕ} : Fin (m+1) ⊕ Fin (m+1) → Grid (2*m+1) :=
  Sum.elim boundaryH boundaryV

theorem delta_mixed {m : ℕ} (h : CheckGrid m → F2) (e : Edge m) :
    delta (gridCoefficient h) (mixed e) = gradient h e := by
  cases e with
  | inl e => exact delta_horizontal h e
  | inr e => exact delta_vertical h e

theorem delta_boundary {m : ℕ} (h : CheckGrid m → F2) (s : Fin (m+1) ⊕ Fin (m+1)) :
    delta (gridCoefficient h) (boundary s) = trace h s := by
  cases s with
  | inl j => exact delta_boundaryH h j
  | inr i => exact delta_boundaryV h i

/-- Both copies of the last corner are different grid data coordinates. -/
theorem boundary_corner_distinct (m : ℕ) :
    boundaryH (Fin.last m) ≠ boundaryV (Fin.last m) := by
  intro he
  have hv := congrArg (fun p => p.1.val) he
  simp only [boundaryH, boundaryV, Fin.val_last] at hv
  omega

/-- Every odd side is exactly a grid size treated above, including L=1. -/
theorem odd_side_parameter {L : ℕ} (hL : L % 2 = 1) :
    L = 2*((L-1)/2)+1 := by omega

/-- Transport only along equality of the same grid side, with no gluing. -/
def gridCast {N L : ℕ} (he : N = L) : Grid N ≃ Grid L := by
  subst L
  exact Equiv.refl _

@[simp] theorem gridCast_values {N L : ℕ} (he : N = L) (q : Grid N) :
    ((gridCast he q).1.val, (gridCast he q).2.val) = (q.1.val,q.2.val) := by
  subst L
  rfl

lemma delta_gridCast {N L : ℕ} (he : N = L) (c : Grid N → F2) (q : Grid N) :
    delta (fun p => c ((gridCast he).symm p)) (gridCast he q) = delta c q := by
  subst L
  rfl

def checkEmbedOdd {L : ℕ} (hL : L%2=1) (p : CheckGrid ((L-1)/2)) : Grid L :=
  gridCast (odd_side_parameter hL).symm (checkEmbed ((L-1)/2) p)

theorem checkEmbedOdd_injective {L : ℕ} (hL : L%2=1) :
    Function.Injective (checkEmbedOdd hL) :=
  (gridCast (odd_side_parameter hL).symm).injective.comp (checkEmbed_injective _)

theorem checkEmbedOdd_coordinates {L : ℕ} (hL : L%2=1) (p : CheckGrid ((L-1)/2)) :
    ((checkEmbedOdd hL p).1.val, (checkEmbedOdd hL p).2.val) =
      (2*p.1.val,2*p.2.val) := by
  exact gridCast_values _ _

def gridCoefficientOdd {L : ℕ} (hL : L%2=1) (h : CheckGrid ((L-1)/2) → F2)
    (q : Grid L) : F2 :=
  gridCoefficient h ((gridCast (odd_side_parameter hL).symm).symm q)

def mixedOdd {L : ℕ} (hL : L%2=1) (e : Edge ((L-1)/2)) : Grid L :=
  gridCast (odd_side_parameter hL).symm (mixed e)

def boundaryOdd {L : ℕ} (hL : L%2=1) (s : Fin ((L-1)/2+1) ⊕ Fin ((L-1)/2+1)) : Grid L :=
  gridCast (odd_side_parameter hL).symm (boundary s)

/-- The precise actual-grid bridge for every odd L, m=(L-1)/2. -/
theorem delta_mixedOdd {L : ℕ} (hL : L%2=1) (h : CheckGrid ((L-1)/2) → F2)
    (e : Edge ((L-1)/2)) :
    delta (gridCoefficientOdd hL h) (mixedOdd hL e) = gradient h e := by
  exact (delta_gridCast (odd_side_parameter hL).symm (gridCoefficient h) (mixed e)).trans
    (delta_mixed h e)

/-- Per-face outward trace only; it makes no statement about shared old-Q rows. -/
theorem delta_boundaryOdd {L : ℕ} (hL : L%2=1) (h : CheckGrid ((L-1)/2) → F2)
    (s : Fin ((L-1)/2+1) ⊕ Fin ((L-1)/2+1)) :
    delta (gridCoefficientOdd hL h) (boundaryOdd hL s) = trace h s := by
  exact (delta_gridCast (odd_side_parameter hL).symm (gridCoefficient h) (boundary s)).trans
    (delta_boundary h s)

end FractionalDimension.RectangleTrace
