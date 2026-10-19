import FractionalDimension.SubdivisionLiftPairing

/-!
# Exact physical middle-map weights

The formula is unconditional. Its length-L lower estimate explicitly requires
at least two opposite-type incidences at every nonzero seed coordinate.
-/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

noncomputable def binaryWordWeight {A : Type*} [Fintype A] (w : A → F2) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => w a ≠ 0)).card

theorem binaryWordWeight_eq_sum {A : Type*} [Fintype A] (w : A → F2) :
    binaryWordWeight w = ∑ a : A, if w a ≠ 0 then 1 else 0 := by
  classical
  simpa only [binaryWordWeight, Nat.cast_id] using
    (Finset.sum_boole (fun a => w a ≠ 0) (Finset.univ : Finset A) :
      (∑ a : A, if w a ≠ 0 then (1 : ℕ) else 0) = _).symm

noncomputable def incidenceDegree {A B : Type*} [Fintype A]
    (H : A → B → F2) (b : B) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => H a b = 1)).card

/-- Sum actual incidence occurrences by their original qubit endpoint. -/
theorem incidence_sum_by_qubit {A B : Type*} [Fintype A] [Fintype B]
    (H : A → B → F2) (f : B → ℕ) :
    (∑ e : {e : A × B // H e.1 e.2 = 1}, f e.val.2) =
      ∑ b : B, incidenceDegree H b * f b := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : A × B => H e.1 e.2 = 1))
    (by intro e; simp) (fun e : A × B => f e.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_filter]
  simp only [incidenceDegree, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem liftX_qCount_value (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (a : QCountForm C L) :
    liftX C L w (qCountSite C L hodd a) =
      match a with
      | .inl q => w q
      | .inr (.inl (_, _)) => 0
      | .inr (.inr (.inl (e, _))) => w e.val.2
      | .inr (.inr (.inr _)) => 0 := by
  change liftXValue C L w (qCountSite C L hodd a) = _
  rcases a with q | ⟨e, t⟩ | ⟨e, t⟩ | ⟨f, r⟩
  · rfl
  · simp only [liftXValue, qCountSite, qCountRaw, siteKey_site, rawKey_xCount]
  · simp only [liftXValue, qCountSite, qCountRaw, siteKey_site, rawKey_zCount]
  · simp only [liftXValue, qCountSite, qCountRaw, siteKey_site, rawKey_interiorCount]

theorem liftZ_qCount_value (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (a : QCountForm C L) :
    liftZ C L w (qCountSite C L hodd a) =
      match a with
      | .inl q => w q
      | .inr (.inl (e, _)) => w e.val.2
      | .inr (.inr (.inl (_, _))) => 0
      | .inr (.inr (.inr _)) => 0 := by
  change liftZValue C L w (qCountSite C L hodd a) = _
  rcases a with q | ⟨e, t⟩ | ⟨e, t⟩ | ⟨f, r⟩
  · rfl
  · simp only [liftZValue, qCountSite, qCountRaw, siteKey_site, rawKey_xCount]
  · simp only [liftZValue, qCountSite, qCountRaw, siteKey_site, rawKey_zCount]
  · simp only [liftZValue, qCountSite, qCountRaw, siteKey_site, rawKey_interiorCount]

open scoped Classical
section FiniteWeight
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

/-- Exact weight counts original qubits and their actual opposite incidence chains. -/
theorem liftX_weight_eq_edges (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) :
    binaryWordWeight (liftX C L w) = binaryWordWeight w + ((L - 1) / 2) *
      (∑ e : ZEdge C, if w e.val.2 ≠ 0 then 1 else 0) := by
  classical
  have hcoords : Fintype.card (CountCoord L 1) = (L - 1) / 2 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (countCoordEquiv L 1 hodd (by decide))
  rw [binaryWordWeight_eq_sum,
    ← (qCountEquiv C L hodd).sum_comp
      (fun a : QSite C L => if liftX C L w a ≠ 0 then (1 : ℕ) else 0)]
  change (∑ a : QCountForm C L,
    if liftX C L w (qCountSite C L hodd a) ≠ 0 then (1 : ℕ) else 0) = _
  have hs (k : ℕ) : (∑ _t : CountCoord L 1, k) = ((L - 1) / 2) * k := by
    simp only [Finset.sum_const, Finset.card_univ, hcoords, nsmul_eq_mul, Nat.cast_id]
  simp [QCountForm, Fintype.sum_sum_type, Fintype.sum_prod_type,
    liftX_qCount_value, binaryWordWeight_eq_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simpa only using hs (if w e.val.2 = 0 then 0 else 1)

/-- Exact disjoint-region formula, with the true original incidence degrees. -/
theorem liftX_weight_eq_degrees (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) :
    binaryWordWeight (liftX C L w) =
      ∑ q : Q, (1 + ((L - 1) / 2) * incidenceDegree C.HZ q) *
        (if w q ≠ 0 then 1 else 0) := by
  rw [liftX_weight_eq_edges C L hodd w,
    incidence_sum_by_qubit C.HZ (fun q => if w q ≠ 0 then 1 else 0),
    binaryWordWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The length-L amplification follows from the explicit opposite-degree lower bound. -/
theorem liftX_weight_lower (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hdegree : ∀ q : Q, w q ≠ 0 → 2 ≤ incidenceDegree C.HZ q) :
    L * binaryWordWeight w ≤ binaryWordWeight (liftX C L w) := by
  rw [liftX_weight_eq_degrees C L hodd w, binaryWordWeight_eq_sum, Finset.mul_sum]
  have hbalance : L = 1 + 2 * ((L - 1) / 2) := by omega
  apply Finset.sum_le_sum
  intro q _
  split_ifs with hq
  all_goals first
    | omega
    | have hd := hdegree q hq
      have hm := Nat.mul_le_mul_left ((L - 1) / 2) hd
      omega

/-- The true weight upper bound uses only the stated opposite-incidence degree bound. -/
theorem liftX_weight_upper (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (D : ℕ)
    (hdegree : ∀ q : Q, w q ≠ 0 → incidenceDegree C.HZ q ≤ D) :
    binaryWordWeight (liftX C L w) ≤ (1 + ((L - 1) / 2) * D) * binaryWordWeight w := by
  rw [liftX_weight_eq_degrees C L hodd w, binaryWordWeight_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  split_ifs with hq
  all_goals first
    | omega
    | have hd := hdegree q hq
      have hm := Nat.mul_le_mul_left ((L - 1) / 2) hd
      omega

/-- Exact weight counts original qubits and their actual opposite incidence chains. -/
theorem liftZ_weight_eq_edges (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) :
    binaryWordWeight (liftZ C L w) = binaryWordWeight w + ((L - 1) / 2) *
      (∑ e : XEdge C, if w e.val.2 ≠ 0 then 1 else 0) := by
  classical
  have hcoords : Fintype.card (CountCoord L 1) = (L - 1) / 2 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (countCoordEquiv L 1 hodd (by decide))
  rw [binaryWordWeight_eq_sum,
    ← (qCountEquiv C L hodd).sum_comp
      (fun a : QSite C L => if liftZ C L w a ≠ 0 then (1 : ℕ) else 0)]
  change (∑ a : QCountForm C L,
    if liftZ C L w (qCountSite C L hodd a) ≠ 0 then (1 : ℕ) else 0) = _
  have hs (k : ℕ) : (∑ _t : CountCoord L 1, k) = ((L - 1) / 2) * k := by
    simp only [Finset.sum_const, Finset.card_univ, hcoords, nsmul_eq_mul, Nat.cast_id]
  simp [QCountForm, Fintype.sum_sum_type, Fintype.sum_prod_type,
    liftZ_qCount_value, binaryWordWeight_eq_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simpa only using hs (if w e.val.2 = 0 then 0 else 1)

/-- Exact disjoint-region formula, with the true original incidence degrees. -/
theorem liftZ_weight_eq_degrees (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) :
    binaryWordWeight (liftZ C L w) =
      ∑ q : Q, (1 + ((L - 1) / 2) * incidenceDegree C.HX q) *
        (if w q ≠ 0 then 1 else 0) := by
  rw [liftZ_weight_eq_edges C L hodd w,
    incidence_sum_by_qubit C.HX (fun q => if w q ≠ 0 then 1 else 0),
    binaryWordWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The length-L amplification follows from the explicit opposite-degree lower bound. -/
theorem liftZ_weight_lower (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (hdegree : ∀ q : Q, w q ≠ 0 → 2 ≤ incidenceDegree C.HX q) :
    L * binaryWordWeight w ≤ binaryWordWeight (liftZ C L w) := by
  rw [liftZ_weight_eq_degrees C L hodd w, binaryWordWeight_eq_sum, Finset.mul_sum]
  have hbalance : L = 1 + 2 * ((L - 1) / 2) := by omega
  apply Finset.sum_le_sum
  intro q _
  split_ifs with hq
  all_goals first
    | omega
    | have hd := hdegree q hq
      have hm := Nat.mul_le_mul_left ((L - 1) / 2) hd
      omega

/-- The true weight upper bound uses only the stated opposite-incidence degree bound. -/
theorem liftZ_weight_upper (C : TannerSquares X Q Z F) (L : ℕ) (hodd : L % 2 = 1)
    (w : Q → F2) (D : ℕ)
    (hdegree : ∀ q : Q, w q ≠ 0 → incidenceDegree C.HX q ≤ D) :
    binaryWordWeight (liftZ C L w) ≤ (1 + ((L - 1) / 2) * D) * binaryWordWeight w := by
  rw [liftZ_weight_eq_degrees C L hodd w, binaryWordWeight_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  split_ifs with hq
  all_goals first
    | omega
    | have hd := hdegree q hq
      have hm := Nat.mul_le_mul_left ((L - 1) / 2) hd
      omega

end FiniteWeight
end FractionalDimension.Subdivision
