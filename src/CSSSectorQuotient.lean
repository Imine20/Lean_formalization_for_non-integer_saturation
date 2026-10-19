import CSSSectorOperators

/-! Finite sectors are constructed from supported binary Pauli classes modulo
actual stabilizers, rather than supplied by a syndrome certificate. -/
namespace CSSErrorSectors
noncomputable section
open CSSHilbert FractionalDimension
open scoped BigOperators
variable {n : ℕ}

abbrev Error (R : Finset (Fin n)) := {p : Pauli n // Supported p R}

instance errorFintype (R : Finset (Fin n)) : Fintype (Error R) := Fintype.ofFinite _

lemma supported_add {R : Finset (Fin n)} (e f : Error R) : Supported (e.val+f.val) R := by
  intro i hi
  exact ⟨by simp [e.property i hi, f.property i hi],
    by simp [e.property i hi, f.property i hi]⟩

def errorSetoid (C : BinaryStabilizer n) (R : Finset (Fin n)) : Setoid (Error R) where
  r e f := e.val + f.val ∈ C.stabilizer
  iseqv := {
    refl := by
      intro e
      have he : e.val+e.val=0 := Prod.ext (bits_add_self _) (bits_add_self _)
      rw [he]
      exact C.stabilizer.zero_mem
    symm := by intro e f h; simpa [add_comm] using h
    trans := by
      intro e f g hef hfg
      have hh := C.stabilizer.add_mem hef hfg
      have he : e.val+f.val+(f.val+g.val)=e.val+g.val := by
        rw [add_assoc, ← add_assoc f.val f.val g.val]
        have hf : f.val+f.val=0 := by ext i <;> exact CharTwo.add_self_eq_zero _
        rw [hf, zero_add]
      rwa [he] at hh }

abbrev Sector (C : BinaryStabilizer n) (R : Finset (Fin n)) := Quotient (errorSetoid C R)

instance sectorFintype (C : BinaryStabilizer n) (R : Finset (Fin n)) :
    Fintype (Sector C R) := Fintype.ofFinite _

def sectorOf (C : BinaryStabilizer n) (R : Finset (Fin n)) (e : Error R) : Sector C R :=
  Quotient.mk (errorSetoid C R) e

def representative (C : BinaryStabilizer n) (R : Finset (Fin n)) (s : Sector C R) : Error R :=
  s.out

@[simp] lemma representative_sector (C : BinaryStabilizer n) (R : Finset (Fin n))
    (s : Sector C R) : sectorOf C R (representative C R s) = s := Quotient.out_eq s

lemma sectorOf_eq_iff (C : BinaryStabilizer n) (R : Finset (Fin n)) (e f : Error R) :
    sectorOf C R e = sectorOf C R f ↔ e.val+f.val ∈ C.stabilizer := Quotient.eq

lemma representative_related (C : BinaryStabilizer n) (R : Finset (Fin n))
    (e : Error R) : (representative C R (sectorOf C R e)).val + e.val ∈ C.stabilizer :=
  (sectorOf_eq_iff C R _ _).mp (representative_sector C R _)

def errorOperator {R : Finset (Fin n)} (e : Error R) : Op (n := n) := P e.val.1 e.val.2

def errorPhase {R : Finset (Fin n)} (e f : Error R) : ℂ :=
  sign (dot e.val.2 (e.val.1+f.val.1))

@[simp] lemma errorOperator_star_mul {R : Finset (Fin n)} (e : Error R) :
    star (errorOperator e) * errorOperator e = 1 := P_star_mul _ _
@[simp] lemma errorOperator_mul_star {R : Finset (Fin n)} (e : Error R) :
    errorOperator e * star (errorOperator e) = 1 := P_mul_star _ _
@[simp] lemma errorPhase_star {R : Finset (Fin n)} (e f : Error R) :
    star (errorPhase e f) = errorPhase e f := conj_sign _
@[simp] lemma errorPhase_sq {R : Finset (Fin n)} (e f : Error R) :
    errorPhase e f * errorPhase e f = 1 := sign_sq _

lemma related_error_action (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    {R : Finset (Fin n)} (e f : Error R) (hef : e.val+f.val ∈ C.stabilizer) :
    star (errorOperator e) * errorOperator f * codeProjection CX CZ =
      errorPhase e f • codeProjection CX CZ := by
  rw [hs] at hef
  rw [errorOperator, errorOperator, P_star_mul_P, smul_mul_assoc]
  exact congrArg (fun T : Op (n := n) => errorPhase e f • T)
    (stabilizer_times_projection CX CZ _ _ hef.1 hef.2)

lemma different_error_sandwich_zero (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e f : Error R)
    (hef : e.val+f.val ∉ C.stabilizer) :
    codeProjection CX CZ * star (errorOperator e) * errorOperator f * codeProjection CX CZ = 0 := by
  have hc : ¬((e.val+f.val).1 ∈ perp CZ ∧ (e.val+f.val).2 ∈ perp CX) := by
    intro h
    exact hef (hcorrect _ (supported_add e f)
      ((centralizer_of_css_stabilizer C CX CZ hs _).mpr h))
  calc
    _ = codeProjection CX CZ * (star (errorOperator e) * errorOperator f) *
        codeProjection CX CZ := by simp only [mul_assoc]
    _ = errorPhase e f • (codeProjection CX CZ *
        P (e.val.1+f.val.1) (e.val.2+f.val.2) * codeProjection CX CZ) := by
      rw [errorOperator, errorOperator, P_star_mul_P, mul_smul_comm, smul_mul_assoc]
      rfl
    _ = 0 := by rw [noncentralizer_sandwich_zero CX CZ (e.val.1+f.val.1)
      (e.val.2+f.val.2) hc, smul_zero]

/-- The actual error image of the original code projection. -/
def errorImage (CX CZ : Submodule (ZMod 2) (Bits n)) {R : Finset (Fin n)}
    (e : Error R) : Op (n := n) :=
  errorOperator e * codeProjection CX CZ * star (errorOperator e)

lemma errorImage_self (CX CZ : Submodule (ZMod 2) (Bits n))
    {R : Finset (Fin n)} (e : Error R) : star (errorImage CX CZ e) = errorImage CX CZ e := by
  simp only [errorImage, star_mul, star_star, codeProjection_self, mul_assoc]

lemma errorImage_sq (CX CZ : Submodule (ZMod 2) (Bits n))
    {R : Finset (Fin n)} (e : Error R) : errorImage CX CZ e * errorImage CX CZ e = errorImage CX CZ e := by
  calc
    _ = errorOperator e * (codeProjection CX CZ *
        (star (errorOperator e) * errorOperator e) * codeProjection CX CZ) *
        star (errorOperator e) := by simp only [errorImage, mul_assoc]
    _ = _ := by simp [errorImage]

lemma errorImage_pair_zero (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (e f : Error R)
    (hef : e.val+f.val ∉ C.stabilizer) : errorImage CX CZ e * errorImage CX CZ f = 0 := by
  calc
    _ = errorOperator e * (codeProjection CX CZ * star (errorOperator e) *
        errorOperator f * codeProjection CX CZ) * star (errorOperator f) := by
          simp only [errorImage, mul_assoc]
    _ = 0 := by rw [different_error_sandwich_zero C CX CZ hs R hcorrect e f hef,
      mul_zero, zero_mul]

lemma errorImage_related (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    {R : Finset (Fin n)} (e f : Error R) (hef : e.val+f.val ∈ C.stabilizer) :
    errorImage CX CZ e = errorImage CX CZ f := by
  have h := related_error_action C CX CZ hs e f hef
  have hleft : errorOperator f * codeProjection CX CZ =
      errorPhase e f • (errorOperator e * codeProjection CX CZ) := by
    have hh := congrArg (fun T : Op (n := n) => errorOperator e * T) h
    simpa only [← mul_assoc, errorOperator_mul_star, one_mul, mul_smul_comm] using hh
  symm
  calc
    errorImage CX CZ f = (errorOperator f * codeProjection CX CZ) *
        star (errorOperator f * codeProjection CX CZ) := by
      simp only [errorImage, star_mul, codeProjection_self, mul_assoc, ← mul_assoc (codeProjection CX CZ),
        codeProjection_sq]
    _ = (errorPhase e f • (errorOperator e * codeProjection CX CZ)) *
        star (errorPhase e f • (errorOperator e * codeProjection CX CZ)) := by rw [hleft]
    _ = errorImage CX CZ e := by
      simp only [star_smul, errorPhase_star, smul_mul_assoc, mul_smul_comm,
        smul_smul, errorPhase_sq, one_smul, star_mul, codeProjection_self]
      simp only [mul_assoc, ← mul_assoc (codeProjection CX CZ), codeProjection_sq, errorImage]

/-- One representative of each actual supported-error class. -/
def sectorProjection (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    (s : Sector C R) : Op (n := n) := errorImage CX CZ (representative C R s)

def sectorCorrection (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n))
    (s : Sector C R) : Op (n := n) :=
  codeProjection CX CZ * star (errorOperator (representative C R s))

lemma sectorProjection_self (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n)) (s : Sector C R) :
    star (sectorProjection C CX CZ R s) = sectorProjection C CX CZ R s := errorImage_self _ _ _

lemma sectorProjection_sq (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n)) (s : Sector C R) :
    sectorProjection C CX CZ R s * sectorProjection C CX CZ R s = sectorProjection C CX CZ R s :=
  errorImage_sq _ _ _

lemma sectorProjection_pair_zero (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (hs : C.stabilizer = CX.prod CZ)
    (R : Finset (Fin n)) (hcorrect : C.Correctable R) (s t : Sector C R) (hst : s ≠ t) :
    sectorProjection C CX CZ R s * sectorProjection C CX CZ R t = 0 := by
  apply errorImage_pair_zero C CX CZ hs R hcorrect
  intro hh
  have he := (sectorOf_eq_iff C R _ _).mpr hh
  exact hst (by simpa using he)

lemma sectorCorrection_sq (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (R : Finset (Fin n)) (s : Sector C R) :
    star (sectorCorrection C CX CZ R s) * sectorCorrection C CX CZ R s =
      sectorProjection C CX CZ R s := by
  simp only [sectorCorrection, star_mul, star_star, codeProjection_self,
    mul_assoc, ← mul_assoc (codeProjection CX CZ), codeProjection_sq, sectorProjection, errorImage]

lemma errorImage_ne_zero (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    {R : Finset (Fin n)} (e : Error R) : errorImage CX CZ e ≠ 0 := by
  intro hz
  have hh : star (errorOperator e) * errorImage CX CZ e * errorOperator e = codeProjection CX CZ := by
    calc
      _ = (star (errorOperator e) * errorOperator e) * codeProjection CX CZ *
          (star (errorOperator e) * errorOperator e) := by simp only [errorImage, mul_assoc]
      _ = _ := by simp
  rw [hz, mul_zero, zero_mul] at hh
  exact codeProjection_ne_zero CX CZ horth hh.symm

/-- The chosen finite classes are DISTINCT actual error-image projections. -/
lemma sectorProjection_injective (C : BinaryStabilizer n)
    (CX CZ : Submodule (ZMod 2) (Bits n)) (horth : CX ≤ perp CZ)
    (hs : C.stabilizer = CX.prod CZ) (R : Finset (Fin n)) (hcorrect : C.Correctable R) :
    Function.Injective (sectorProjection C CX CZ R) := by
  intro s t he
  by_contra hst
  have hz := sectorProjection_pair_zero C CX CZ hs R hcorrect s t hst
  rw [← he, sectorProjection_sq] at hz
  exact errorImage_ne_zero CX CZ horth (representative C R s) hz

end
end CSSErrorSectors
