import FractionalDimension.SubdivisionGrid

/-!
# Actual Tanner-square pairing from proved seed-matrix orthogonality

Every original X-Q-Z length-two path appears in exactly one face and one
of that face's two qubit corners. Pairing is constructed from even finite
common-neighbor sets; the subdivided commutation identity is not assumed.
-/

namespace FractionalDimension.Subdivision

variable {X Q Z : Type*} [Fintype Q]

theorem f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

abbrev Common (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (x : X) (z : Z) :=
  {q : Q // HX x q = 1 ∧ HZ z q = 1}

/-- Matrix commutation implies genuinely even common-qubit cardinality. -/
theorem common_card_even
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0)
    (x : X) (z : Z) : Even (Fintype.card (Common HX HZ x z)) := by
  classical
  have hdot : (∑ q : Q, HX x q * HZ z q) = 0 := by
    have heq := congrFun (congrFun h x) z
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using heq
  have hcount : (∑ q : Q, HX x q * HZ z q) =
      (Fintype.card (Common HX HZ x z) : F2) := by
    calc
      _ = ∑ q : Q, if HX x q = 1 ∧ HZ z q = 1 then (1 : F2) else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        rcases f2_eq_zero_or_one (HX x q) with hx | hx <;>
          rcases f2_eq_zero_or_one (HZ z q) with hz | hz <;> simp [hx, hz]
      _ = (Fintype.card (Common HX HZ x z) : F2) := by
        simpa only [Fintype.card_subtype] using
          (Finset.sum_boole (fun q : Q => HX x q = 1 ∧ HZ z q = 1) Finset.univ :
            (∑ q : Q, if HX x q = 1 ∧ HZ z q = 1 then (1 : F2) else 0) = _)
  rw [hcount] at hdot
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hdot)

/-- The finite pairs are actual pairs, not face counts taken modulo two. -/
noncomputable def commonPairEquiv
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0)
    (x : X) (z : Z) :
    (Fin (Fintype.card (Common HX HZ x z) / 2) × Fin 2) ≃ Common HX HZ x z := by
  classical
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨k, hk⟩ := common_card_even HX HZ h x z
  omega

/-- Face IDs are independent; they retain the old X/Z pair and an individual pair label. -/
abbrev FaceIndex (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :=
  Σ x : X, Σ z : Z, Fin (Fintype.card (Common HX HZ x z) / 2)

noncomputable def pairedSquares
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0) :
    TannerSquares X Q Z (FaceIndex HX HZ) where
  HX := HX
  HZ := HZ
  x := fun f => f.1
  z := fun f => f.2.1
  q0 := fun f => (commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 0)).val
  q1 := fun f => (commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 1)).val
  q_ne := by
    intro f heq
    have heq' :
        commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 0) =
          commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 1) := Subtype.ext heq
    have hp := (commonPairEquiv HX HZ h f.1 f.2.1).injective heq'
    have h01 := congrArg (fun p : Fin (Fintype.card (Common HX HZ f.1 f.2.1) / 2) × Fin 2 => p.2) hp
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  xq0 := fun f => (commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 0)).property.1
  xq1 := fun f => (commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 1)).property.1
  zq0 := fun f => (commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 0)).property.2
  zq1 := fun f => (commonPairEquiv HX HZ h f.1 f.2.1 (f.2.2, 1)).property.2

/-- Every original X-Q-Z path has exactly one paired-face incidence.
This is the global corner fact needed after deduplicating subdivided edges. -/
theorem original_path_has_unique_pair
    (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) (h : HX * HZ.transpose = 0)
    (x : X) (z : Z) (q : Common HX HZ x z) :
    ∃! p : Fin (Fintype.card (Common HX HZ x z) / 2) × Fin 2,
      commonPairEquiv HX HZ h x z p = q := by
  refine ⟨(commonPairEquiv HX HZ h x z).symm q,
    (commonPairEquiv HX HZ h x z).apply_symm_apply q, ?_⟩
  intro p hp
  apply (commonPairEquiv HX HZ h x z).injective
  rw [hp, (commonPairEquiv HX HZ h x z).apply_symm_apply]

end FractionalDimension.Subdivision
