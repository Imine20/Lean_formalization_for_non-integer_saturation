import ConductorTower20261016.FixedBase
import InitialGap.CentralOdd

open scoped BigOperators MatrixGroups
namespace ConductorTower20261016.CentralParity20261016
open ConductorTower20261016 FractionalDimension.ConductorRestriction
noncomputable section

section Generic
variable {G : Type*} [Group G]

def evenPart (c:G) (f:G→ℝ) (x:G) : ℝ := (f x+f (c*x))/2
def oddPart (c:G) (f:G→ℝ) (x:G) : ℝ := (f x-f (c*x))/2

theorem parts_add (c:G) (f:G→ℝ) (x:G) : evenPart c f x+oddPart c f x=f x := by
  dsimp [evenPart,oddPart]
  ring

theorem evenPart_translate (c:G) (hc:c*c=1) (f:G→ℝ) (x:G) :
    evenPart c f (c*x)=evenPart c f x := by
  have hh : c*(c*x)=x := by rw [←mul_assoc,hc,one_mul]
  dsimp [evenPart]
  rw [hh]
  ring

theorem oddPart_translate (c:G) (hc:c*c=1) (f:G→ℝ) (x:G) :
    oddPart c f (c*x)=-oddPart c f x := by
  have hh : c*(c*x)=x := by rw [←mul_assoc,hc,one_mul]
  dsimp [oddPart]
  rw [hh]
  ring

variable [Fintype G]

theorem evenPart_sum (c:G) (f:G→ℝ) : (∑x,evenPart c f x)=∑x,f x := by
  simp only [evenPart]
  rw [←Finset.sum_div,Finset.sum_add_distrib,sum_left_translate c f]
  ring

theorem oddPart_sum (c:G) (f:G→ℝ) : (∑x,oddPart c f x)=0 := by
  simp only [oddPart]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,sum_left_translate c f]
  ring

theorem parts_orthogonal (c:G) (hc:c*c=1) (f:G→ℝ) :
    (∑x,evenPart c f x*oddPart c f x)=0 := by
  have ht := sum_left_translate c (fun x => evenPart c f x*oddPart c f x)
  simp_rw [evenPart_translate c hc,oddPart_translate c hc,mul_neg] at ht
  rw [Finset.sum_neg_distrib] at ht
  linarith

theorem normSq_parts (c:G) (f:G→ℝ) :
    normSq (evenPart c f)+normSq (oddPart c f)=normSq f := by
  have hp (x:G) : (evenPart c f x)^2+(oddPart c f x)^2=((f x)^2+(f (c*x))^2)/2 := by
    dsimp [evenPart,oddPart]
    ring
  have hs : (∑x,(evenPart c f x)^2)+(∑x,(oddPart c f x)^2)=∑x,(f x)^2 := by
    rw [←Finset.sum_add_distrib]
    simp_rw [hp]
    rw [←Finset.sum_div,Finset.sum_add_distrib,sum_left_translate c (fun x => (f x)^2)]
    ring
  unfold normSq
  rw [←add_div,hs]

theorem normSq_nonneg (f:G→ℝ) : 0≤normSq f := by
  unfold normSq
  exact div_nonneg (Finset.sum_nonneg (fun x hx => sq_nonneg (f x))) (by positivity)

/-- Commutation is proved for the actual central -I below; no graph or spectral input occurs. -/
theorem displacement_parts (c:G) (hcentral:∀a:G,c*a=a*c) (a:G) (f:G→ℝ) :
    displacement a (evenPart c f)+displacement a (oddPart c f)=displacement a f := by
  have he (x:G) : c*(a*x)=a*(c*x) := by rw [←mul_assoc,hcentral a,mul_assoc]
  have hp (x:G) : (evenPart c f (a*x)-evenPart c f x)^2+
      (oddPart c f (a*x)-oddPart c f x)^2=
      ((f (a*x)-f x)^2+(f (a*(c*x))-f (c*x))^2)/2 := by
    dsimp [evenPart,oddPart]
    rw [he]
    ring
  unfold displacement
  rw [←Finset.sum_add_distrib]
  simp_rw [hp]
  rw [←Finset.sum_div,Finset.sum_add_distrib,sum_left_translate c (fun x => (f (a*x)-f x)^2)]
  ring

theorem displacement_parts_orthogonal (c:G) (hc:c*c=1)
    (hcentral:∀a:G,c*a=a*c) (a:G) (f:G→ℝ) :
    (∑x,(evenPart c f (a*x)-evenPart c f x)*(oddPart c f (a*x)-oddPart c f x))=0 := by
  let F : G→ℝ := fun x => (evenPart c f (a*x)-evenPart c f x)*(oddPart c f (a*x)-oddPart c f x)
  have he (x:G) : a*(c*x)=c*(a*x) := by rw [←mul_assoc,←hcentral a,mul_assoc]
  have hp (x:G) : F (c*x)=-F x := by
    dsimp [F]
    rw [he,evenPart_translate c hc,evenPart_translate c hc,oddPart_translate c hc,oddPart_translate c hc]
    ring
  have ht := sum_left_translate c F
  simp_rw [hp] at ht
  rw [Finset.sum_neg_distrib] at ht
  exact (by linarith : (∑x,F x)=0)

theorem rawEnergy_parts (c:G) (hcentral:∀a:G,c*a=a*c) (s:List G) (f:G→ℝ) :
    rawEnergy s (evenPart c f)+rawEnergy s (oddPart c f)=rawEnergy s f := by
  induction s with
  | nil => simp [rawEnergy]
  | cons a s ih =>
    have hp := displacement_parts c hcentral a f
    simp only [rawEnergy,List.map_cons,List.sum_cons] at ih ⊢
    linarith

theorem energy_parts (c:G) (hcentral:∀a:G,c*a=a*c) (s:List G) (f:G→ℝ) :
    energy s (evenPart c f)+energy s (oddPart c f)=energy s f := by
  unfold energy
  rw [←add_div,rawEnergy_parts c hcentral s f]

/-- Exact probability normalization of the existing central-odd theorem. -/
theorem five_odd_energy (s t c:G) (f:G→ℝ) (hf:∀x,f (c*x)=-f x) :
    (2/5:ℝ)*normSq f≤energy [s,s⁻¹,t,t⁻¹,c] f := by
  have h := InitialGap.central_odd_energy s t c f hf
  have hr : (2/5:ℝ)*(∑x,(f x)^2)≤(1/10:ℝ)*rawEnergy [s,s⁻¹,t,t⁻¹,c] f := by
    simpa only [rawEnergy,displacement,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Finset.sum_add_distrib,add_zero,add_assoc] using h
  have hcard : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ = ((2/5:ℝ)*(∑x,(f x)^2))/(Fintype.card G:ℝ) := by unfold normSq; ring
    _ ≤ ((1/10:ℝ)*rawEnergy [s,s⁻¹,t,t⁻¹,c] f)/(Fintype.card G:ℝ) :=
      div_le_div_of_nonneg_right hr hcard.le
    _ = _ := by
      unfold energy
      simp only [List.length_cons,List.length_nil]
      norm_num
      field_simp
      ring

end Generic

/-- The ORIGINAL integral central occurrence reduces to genuine matrix negation. -/
theorem integralReduction_negOne (n:ℕ) :
    integralReduction n (-1:Matrix.SpecialLinearGroup (Fin 2) ℤ)=(-1:G n) := by
  ext i j
  simp [integralReduction]

theorem reducedList_actual_five (n:ℕ) : reducedList n=
    [integralReduction n ModularGroup.S,(integralReduction n ModularGroup.S)⁻¹,
     integralReduction n ModularGroup.T,(integralReduction n ModularGroup.T)⁻¹,(-1:G n)] := by
  change [integralReduction n ModularGroup.S,integralReduction n (ModularGroup.S⁻¹),
    integralReduction n ModularGroup.T,integralReduction n (ModularGroup.T⁻¹),integralReduction n (-1)]=_
  rw [map_inv,map_inv,integralReduction_negOne]

def ambientEven (n:ℕ) (f:G n→ℝ) : G n→ℝ := evenPart (-1) f
def ambientOdd (n:ℕ) (f:G n→ℝ) : G n→ℝ := oddPart (-1) f

@[simp] theorem ambientEven_apply (n:ℕ) (f:G n→ℝ) (x:G n) :
    ambientEven n f x=(f x+f (-x))/2 := by simp [ambientEven,evenPart]
@[simp] theorem ambientOdd_apply (n:ℕ) (f:G n→ℝ) (x:G n) :
    ambientOdd n f x=(f x-f (-x))/2 := by simp [ambientOdd,oddPart]

theorem ambientEven_neg (n:ℕ) (f:G n→ℝ) (x:G n) : ambientEven n f (-x)=ambientEven n f x := by
  simpa only [ambientEven,neg_one_mul] using evenPart_translate (-1:G n) (by simp) f x

theorem ambientOdd_neg (n:ℕ) (f:G n→ℝ) (x:G n) : ambientOdd n f (-x)=-ambientOdd n f x := by
  simpa only [ambientOdd,neg_one_mul] using oddPart_translate (-1:G n) (by simp) f x

theorem ambient_parts_add (n:ℕ) (f:G n→ℝ) (x:G n) :
    ambientEven n f x+ambientOdd n f x=f x := parts_add (-1) f x

theorem ambientEven_sum (n:ℕ) (f:G n→ℝ) : (∑x,ambientEven n f x)=∑x,f x :=
  evenPart_sum (-1) f

theorem ambientOdd_sum (n:ℕ) (f:G n→ℝ) : (∑x,ambientOdd n f x)=0 :=
  oddPart_sum (-1) f

theorem ambient_parts_orthogonal (n:ℕ) (f:G n→ℝ) :
    (∑x,ambientEven n f x*ambientOdd n f x)=0 :=
  parts_orthogonal (-1) (by simp) f

theorem ambient_displacement_parts_orthogonal (n:ℕ) (a:G n) (f:G n→ℝ) :
    (∑x,(ambientEven n f (a*x)-ambientEven n f x)*(ambientOdd n f (a*x)-ambientOdd n f x))=0 :=
  displacement_parts_orthogonal (-1) (by simp) (by intro a; simp) a f

theorem ambient_parts_norm (n:ℕ) (f:G n→ℝ) :
    normSq (ambientEven n f)+normSq (ambientOdd n f)=normSq f := normSq_parts (-1) f

theorem ambient_parts_energy (n:ℕ) (f:G n→ℝ) :
    energy (reducedList n) (ambientEven n f)+energy (reducedList n) (ambientOdd n f)=energy (reducedList n) f := by
  exact energy_parts (-1:G n) (by intro a; simp) (reducedList n) f

theorem ambient_odd_gap (n:ℕ) (f:G n→ℝ) (hf:∀x,f (-x)=-f x) :
    (2/5:ℝ)*normSq f≤energy (reducedList n) f := by
  rw [reducedList_actual_five]
  exact five_odd_energy _ _ _ f (by simpa only [neg_one_mul] using hf)

/-- A conditional REDUCTION: only central-EVEN mean-zero functions require an analytic gap.
The odd gap is derived from the actual -I occurrence, and all original occurrences remain. -/
theorem ambient_poincare_from_even (n:ℕ) (g:ℝ)
    (hEven:∀f:G n→ℝ, (∀x,f (-x)=f x) → (∑x,f x)=0 →
      g*normSq f≤energy (reducedList n) f)
    (f:G n→ℝ) (hf:(∑x,f x)=0) :
    min g (2/5)*normSq f≤energy (reducedList n) f := by
  have he : (∑x,ambientEven n f x)=0 := by
    rw [show (∑x,ambientEven n f x)=∑x,f x from evenPart_sum (-1) f]
    exact hf
  have hE := hEven (ambientEven n f) (ambientEven_neg n f) he
  have hO := ambient_odd_gap n (ambientOdd n f) (ambientOdd_neg n f)
  have hEn := normSq_nonneg (ambientEven n f)
  have hOn := normSq_nonneg (ambientOdd n f)
  have hminE := mul_le_mul_of_nonneg_right (min_le_left g (2/5)) hEn
  have hminO := mul_le_mul_of_nonneg_right (min_le_right g (2/5)) hOn
  have hnorm := ambient_parts_norm n f
  have henergy := ambient_parts_energy n f
  rw [←hnorm,mul_add]
  exact (add_le_add (hminE.trans hE) (hminO.trans hO)).trans_eq henergy

/-- Constants are chosen BEFORE all levels and all functions. This theorem does not
assert existence of the even-subspace analytic input. -/
theorem uniform_ambient_poincare_from_even (g:ℝ) (hg:0<g)
    (hEven:∀n:ℕ, ∀f:G n→ℝ, (∀x,f (-x)=f x) → (∑x,f x)=0 →
      g*normSq f≤energy (reducedList n) f) :
    ∃δ:ℝ, 0<δ ∧ ∀n:ℕ, ∀f:G n→ℝ, (∑x,f x)=0 →
      δ*normSq f≤energy (reducedList n) f := by
  refine ⟨min g (2/5),lt_min hg (by norm_num),?_⟩
  intro n f hf
  exact ambient_poincare_from_even n g (hEven n) f hf

end
end ConductorTower20261016.CentralParity20261016
