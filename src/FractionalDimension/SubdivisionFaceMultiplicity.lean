import FractionalDimension.SubdivisionUniquePath

/-! Actual face multiplicity is bounded by the old row and opposite column
degrees. Unique original paths prevent duplicate named faces in the count. -/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*} (C : TannerSquares X Q Z F)
    (hpaths : ∀ x q z, C.HX x q = 1 → C.HZ z q = 1 →
      ∃! p : F × Fin 2, PathMatch C x q z p)

open scoped Classical
include hpaths

/-- The q0 corner and its two original check IDs determine a named face. -/
theorem face_eq_of_q0_x_z_eq (f g : F)
    (hx : C.x f = C.x g) (hq : C.q0 f = C.q0 g) (hz : C.z f = C.z g) : f = g := by
  obtain ⟨p, _, hp⟩ := hpaths (C.x f) (C.q0 f) (C.z f) (C.xq0 f) (C.zq0 f)
  have hf : PathMatch C (C.x f) (C.q0 f) (C.z f) (f, 0) := by
    exact ⟨rfl, rfl, by simp [qCorner]⟩
  have hg : PathMatch C (C.x f) (C.q0 f) (C.z f) (g, 0) := by
    exact ⟨hx.symm, hz.symm, by simpa [qCorner] using hq.symm⟩
  exact congrArg Prod.fst ((hp (f, 0) hf).trans (hp (g, 0) hg).symm)

section Finite
variable [Fintype X] [Fintype Q] [Fintype Z] [Fintype F]

omit [Fintype X] in
/-- Inject actual faces over x into an actual HX row followed by an HZ column. -/
theorem x_faces_card_le_incidence_sum (x : X) :
    Fintype.card {f : F // C.x f = x} ≤
      ∑ q : {q : Q // C.HX x q = 1}, Fintype.card {z : Z // C.HZ z q.val = 1} := by
  classical
  let T := Σ q : {q : Q // C.HX x q = 1}, {z : Z // C.HZ z q.val = 1}
  let emb : {f : F // C.x f = x} → T := fun f =>
    ⟨⟨C.q0 f.val, by simpa only [f.property] using C.xq0 f.val⟩,
      ⟨C.z f.val, C.zq0 f.val⟩⟩
  have hi : Function.Injective emb := by
    intro f g h
    have hq : C.q0 f.val = C.q0 g.val := congrArg (fun t : T => t.1.val) h
    have hz : C.z f.val = C.z g.val := congrArg (fun t : T => t.2.val) h
    apply Subtype.ext
    exact face_eq_of_q0_x_z_eq C hpaths f.val g.val
      (f.property.trans g.property.symm) hq hz
  calc
    Fintype.card {f : F // C.x f = x} ≤ Fintype.card T :=
      Fintype.card_le_of_injective emb hi
    _ = ∑ q : {q : Q // C.HX x q = 1}, Fintype.card {z : Z // C.HZ z q.val = 1} := by
      simp only [T, Fintype.card_sigma]

omit [Fintype X] in
/-- Actual X-owned face count at most rowDegree(HX)*columnDegree(HZ). -/
theorem x_faces_card_le_degree_product (x : X) (Dx Dz : ℕ)
    (hrow : Fintype.card {q : Q // C.HX x q = 1} ≤ Dx)
    (hcol : ∀ q : Q, Fintype.card {z : Z // C.HZ z q = 1} ≤ Dz) :
    Fintype.card {f : F // C.x f = x} ≤ Dx * Dz := by
  calc
    _ ≤ ∑ q : {q : Q // C.HX x q = 1}, Fintype.card {z : Z // C.HZ z q.val = 1} :=
      x_faces_card_le_incidence_sum C hpaths x
    _ ≤ ∑ _q : {q : Q // C.HX x q = 1}, Dz :=
      Finset.sum_le_sum (fun q _ => hcol q.val)
    _ = Fintype.card {q : Q // C.HX x q = 1} * Dz := by simp
    _ ≤ Dx * Dz := Nat.mul_le_mul_right Dz hrow

omit [Fintype X] in
/-- The uniform face-cone bound is independent of the subdivision side length. -/
theorem x_faces_card_le_degree_square (x : X) (D : ℕ)
    (hrow : Fintype.card {q : Q // C.HX x q = 1} ≤ D)
    (hcol : ∀ q : Q, Fintype.card {z : Z // C.HZ z q = 1} ≤ D) :
    Fintype.card {f : F // C.x f = x} ≤ D ^ 2 := by
  simpa only [pow_two] using x_faces_card_le_degree_product C hpaths x D D hrow hcol

omit [Fintype Z] in
/-- The dual count uses an actual HZ row followed by an HX column. -/
theorem z_faces_card_le_incidence_sum (z : Z) :
    Fintype.card {f : F // C.z f = z} ≤
      ∑ q : {q : Q // C.HZ z q = 1}, Fintype.card {x : X // C.HX x q.val = 1} := by
  classical
  let T := Σ q : {q : Q // C.HZ z q = 1}, {x : X // C.HX x q.val = 1}
  let emb : {f : F // C.z f = z} → T := fun f =>
    ⟨⟨C.q0 f.val, by simpa only [f.property] using C.zq0 f.val⟩,
      ⟨C.x f.val, C.xq0 f.val⟩⟩
  have hi : Function.Injective emb := by
    intro f g h
    have hq : C.q0 f.val = C.q0 g.val := congrArg (fun t : T => t.1.val) h
    have hx : C.x f.val = C.x g.val := congrArg (fun t : T => t.2.val) h
    apply Subtype.ext
    exact face_eq_of_q0_x_z_eq C hpaths f.val g.val hx hq
      (f.property.trans g.property.symm)
  calc
    Fintype.card {f : F // C.z f = z} ≤ Fintype.card T :=
      Fintype.card_le_of_injective emb hi
    _ = ∑ q : {q : Q // C.HZ z q = 1}, Fintype.card {x : X // C.HX x q.val = 1} := by
      simp only [T, Fintype.card_sigma]

omit [Fintype Z] in
theorem z_faces_card_le_degree_product (z : Z) (Dz Dx : ℕ)
    (hrow : Fintype.card {q : Q // C.HZ z q = 1} ≤ Dz)
    (hcol : ∀ q : Q, Fintype.card {x : X // C.HX x q = 1} ≤ Dx) :
    Fintype.card {f : F // C.z f = z} ≤ Dz * Dx := by
  calc
    _ ≤ ∑ q : {q : Q // C.HZ z q = 1}, Fintype.card {x : X // C.HX x q.val = 1} :=
      z_faces_card_le_incidence_sum C hpaths z
    _ ≤ ∑ _q : {q : Q // C.HZ z q = 1}, Dx :=
      Finset.sum_le_sum (fun q _ => hcol q.val)
    _ = Fintype.card {q : Q // C.HZ z q = 1} * Dx := by simp
    _ ≤ Dz * Dx := Nat.mul_le_mul_right Dx hrow

omit [Fintype Z] in
theorem z_faces_card_le_degree_square (z : Z) (D : ℕ)
    (hrow : Fintype.card {q : Q // C.HZ z q = 1} ≤ D)
    (hcol : ∀ q : Q, Fintype.card {x : X // C.HX x q = 1} ≤ D) :
    Fintype.card {f : F // C.z f = z} ≤ D ^ 2 := by
  simpa only [pow_two] using z_faces_card_le_degree_product C hpaths z D D hrow hcol

end Finite
end FractionalDimension.Subdivision
