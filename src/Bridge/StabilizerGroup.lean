import Bridge.Pauli
namespace CSSHilbert
noncomputable section
variable {n : ℕ}
abbrev OperatorUnits (n : ℕ) := (Module.End ℂ (Hilbert n))ˣ

def pauliUnit (a b : Bits n) : OperatorUnits n where
  val := P a b
  inv := (Z b).comp (X a)
  val_inv := by
    apply LinearMap.ext
    intro f
    change X a (Z b (Z b (X a f))) = f
    have hz := LinearMap.congr_fun (Z_involution b) (X a f)
    change Z b (Z b (X a f)) = X a f at hz
    rw [hz]
    exact LinearMap.congr_fun (X_involution a) f
  inv_val := by
    apply LinearMap.ext
    intro f
    change Z b (X a (X a (Z b f))) = f
    have hx := LinearMap.congr_fun (X_involution a) (Z b f)
    change X a (X a (Z b f)) = Z b f at hx
    rw [hx]
    exact LinearMap.congr_fun (Z_involution b) f

@[simp] theorem pauliUnit_zero : pauliUnit (0 : Bits n) 0 = 1 := by
  apply Units.ext
  change P 0 0 = LinearMap.id
  simp [P]

theorem pauliUnit_mul (a b c d : Bits n) (h : dot b c = 0) :
    pauliUnit a b * pauliUnit c d = pauliUnit (a+c) (b+d) := by
  apply Units.ext
  change (P a b).comp (P c d) = P (a+c) (b+d)
  rw [P_mul, h, sign_zero, one_smul]

def actualStabilizer (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ) :
    Subgroup (OperatorUnits n) where
  carrier := {u | ∃ a ∈ CX, ∃ b ∈ CZ, u = pauliUnit a b}
  one_mem' := ⟨0,CX.zero_mem,0,CZ.zero_mem,pauliUnit_zero.symm⟩
  mul_mem' := by
    rintro u v ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,CX.add_mem ha hc,b+d,CZ.add_mem hb hd,pauliUnit_mul a b c d (h hc b hb)⟩
  inv_mem' := by
    rintro u ⟨a,ha,b,hb,rfl⟩
    refine ⟨a,ha,b,hb,?_⟩
    have he : pauliUnit a b * pauliUnit a b = 1 := by
      rw [pauliUnit_mul a b a b (h ha b hb), bits_add_self, bits_add_self, pauliUnit_zero]
    exact inv_eq_of_mul_eq_one_left he

/-- An arbitrary (possibly infinite or redundant) family generates precisely its row-span group. -/
theorem closure_rows {ι κ : Type*} (hx : ι → Bits n) (hz : κ → Bits n)
    (h : Submodule.span (ZMod 2) (Set.range hx) ≤
      perp (Submodule.span (ZMod 2) (Set.range hz))) :
    Subgroup.closure (Set.range (fun i => pauliUnit (hx i) 0) ∪
      Set.range (fun j => pauliUnit 0 (hz j))) =
    actualStabilizer _ _ h := by
  let G := Subgroup.closure (Set.range (fun i => pauliUnit (hx i) 0) ∪
      Set.range (fun j => pauliUnit 0 (hz j)))
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro u (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨hx i,Submodule.subset_span ⟨i,rfl⟩,0,Submodule.zero_mem _,rfl⟩
    · exact ⟨0,Submodule.zero_mem _,hz j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  · rintro u ⟨a,ha,b,hb,rfl⟩
    have hxmem : pauliUnit a 0 ∈ G := by
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        exact Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)
      | zero => simpa using G.one_mem
      | add a c _ _ ha hc =>
        simpa only [pauliUnit_mul a 0 c 0 (by simp [dot]), add_zero] using G.mul_mem ha hc
      | smul c a _ ha =>
        fin_cases c
        · change pauliUnit ((0 : ZMod 2) • a) 0 ∈ G
          simpa only [zero_smul, pauliUnit_zero] using G.one_mem
        · change pauliUnit ((1 : ZMod 2) • a) 0 ∈ G
          simpa only [one_smul] using ha
    have hzmem : pauliUnit 0 b ∈ G := by
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j,rfl⟩ := hb
        exact Subgroup.subset_closure (Or.inr ⟨j,rfl⟩)
      | zero => simpa using G.one_mem
      | add b d _ _ hb hd =>
        simpa only [pauliUnit_mul 0 b 0 d (by simp), add_zero] using G.mul_mem hb hd
      | smul c b _ hb =>
        fin_cases c
        · change pauliUnit 0 ((0 : ZMod 2) • b) ∈ G
          simpa only [zero_smul, pauliUnit_zero] using G.one_mem
        · change pauliUnit 0 ((1 : ZMod 2) • b) ∈ G
          simpa only [one_smul] using hb
    simpa only [pauliUnit_mul a 0 0 b (by simp), add_zero, zero_add] using G.mul_mem hxmem hzmem
end
end CSSHilbert
