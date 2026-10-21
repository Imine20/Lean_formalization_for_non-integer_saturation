import Bridge.Faithful
import Bridge.Detectability
import FractionalDimension.IndexedPresentations

/-! Actual physical CSS generating presentations have their full binary span
and exactly their named-row support graph, including arbitrary index types. -/
namespace CSSHilbert
open FractionalDimension
noncomputable section
variable {n : ℕ}

/-- A nonzero scalar Pauli fixes the actual nonzero CSS code precisely when it
is the canonical stabilizer representative, with scalar one. -/
theorem phase_fixes_code_iff (CX CZ : Submodule (ZMod 2) (Bits n))
    (h : CX ≤ perp CZ) (c : ℂ) (hc : c ≠ 0) (a b : Bits n) :
    (∀ f : cosetCode CX CZ, c • P a b f.val = f.val) ↔
      c = 1 ∧ a ∈ CX ∧ b ∈ CZ := by
  constructor
  · intro hfix
    have hP (f : cosetCode CX CZ) : P a b f.val = c⁻¹ • f.val := by
      calc
        P a b f.val = c⁻¹ • (c • P a b f.val) := by simp [smul_smul, hc]
        _ = c⁻¹ • f.val := congrArg (fun v : Hilbert n => c⁻¹ • v) (hfix f)
    have hcomp : compression CX CZ a b = c⁻¹ • LinearMap.id := by
      apply LinearMap.ext
      intro f
      change (cosetCode CX CZ).orthogonalProjection (P a b f.val) = c⁻¹ • f
      rw [hP, map_smul, Submodule.orthogonalProjection_mem_subspace_eq_self]
    have hcentral : a ∈ perp CZ ∧ b ∈ perp CX := by
      by_contra hn
      have hz := compression_zero CX CZ a b hn
      have he := congrArg (fun T : cosetCode CX CZ →ₗ[ℂ] cosetCode CX CZ =>
        (T (vacuum CX CZ h)).val 0) (hcomp.symm.trans hz)
      have hcinv : c⁻¹ = 0 := by simpa [vacuum_apply] using he
      exact inv_ne_zero hc hcinv
    have hab := (scalar_centralizer_iff CX CZ h a b hcentral.1 hcentral.2).mp ⟨c⁻¹,hcomp⟩
    have he := hfix (vacuum CX CZ h)
    rw [stabilizer_identity CX CZ a b hab.1 hab.2] at he
    have hc1 : c = 1 := by
      have hv := congrArg (fun v : Hilbert n => v 0) he
      simpa [vacuum_apply] using hv
    exact ⟨hc1,hab⟩
  · rintro ⟨rfl,ha,hb⟩ f
    simpa using stabilizer_identity CX CZ a b ha hb f

/-- Every binary subspace inside the orthogonal CSS stabilizer has its genuine
canonical operator subgroup, without assuming it splits into pure sectors. -/
def spanOperatorSubgroup (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ)
    (S : Submodule (ZMod 2) (Pauli n)) (hS : S ≤ CX.prod CZ) : Subgroup (OperatorUnits n) where
  carrier := {u | ∃ p ∈ S, u = pauliUnit p.1 p.2}
  one_mem' := ⟨0,S.zero_mem,pauliUnit_zero.symm⟩
  mul_mem' := by
    rintro u v ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p+q,S.add_mem hp hq,pauliUnit_mul p.1 p.2 q.1 q.2 (h (hS hq).1 p.2 (hS hp).2)⟩
  inv_mem' := by
    rintro u ⟨p,hp,rfl⟩
    refine ⟨p,hp,?_⟩
    have he : pauliUnit p.1 p.2 * pauliUnit p.1 p.2 = 1 := by
      rw [pauliUnit_mul p.1 p.2 p.1 p.2 (h (hS hp).1 p.2 (hS hp).2),
        bits_add_self,bits_add_self,pauliUnit_zero]
    exact inv_eq_of_mul_eq_one_left he

/-- Physical generation of the whole fixed CSS subgroup forces the complete
binary span, not just an independent subset or a graph subspace. -/
theorem span_eq_of_operator_closure {ι : Type*}
    (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ)
    (g : ι → Pauli n)
    (hclosure : Subgroup.closure (Set.range (fun i => pauliUnit (g i).1 (g i).2)) =
      actualStabilizer CX CZ h) :
    Submodule.span (ZMod 2) (Set.range g) = CX.prod CZ := by
  have hrow (i : ι) : g i ∈ CX.prod CZ := by
    have hm : pauliUnit (g i).1 (g i).2 ∈ actualStabilizer CX CZ h := by
      rw [← hclosure]
      exact Subgroup.subset_closure ⟨i,rfl⟩
    obtain ⟨a,ha,b,hb,he⟩ := hm
    have hp := P_injective (g i).1 (g i).2 a b (congrArg Units.val he)
    exact ⟨hp.1 ▸ ha,hp.2 ▸ hb⟩
  have hS : Submodule.span (ZMod 2) (Set.range g) ≤ CX.prod CZ :=
    Submodule.span_le.mpr (by rintro p ⟨i,rfl⟩; exact hrow i)
  apply le_antisymm hS
  intro p hp
  have hcl : Subgroup.closure (Set.range (fun i => pauliUnit (g i).1 (g i).2)) ≤
      spanOperatorSubgroup CX CZ h _ hS := by
    apply (Subgroup.closure_le _).mpr
    rintro u ⟨i,rfl⟩
    exact ⟨g i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  have hu : pauliUnit p.1 p.2 ∈ spanOperatorSubgroup CX CZ h _ hS := by
    apply hcl
    rw [hclosure]
    exact ⟨p.1,hp.1,p.2,hp.2,rfl⟩
  obtain ⟨q,hq,he⟩ := hu
  have hpq := P_injective p.1 p.2 q.1 q.2 (congrArg Units.val he)
  have heq : p=q := Prod.ext hpq.1 hpq.2
  exact heq ▸ hq

/-- Actual nonzero phase-scaled operator generators generate the fixed physical
CSS stabilizer exactly when their phases are canonical and their FULL binary
span is the fixed CSS stabilizer. The index universe and redundancy are free. -/
theorem physical_closure_iff {ι : Type*}
    (CX CZ : Submodule (ZMod 2) (Bits n)) (h : CX ≤ perp CZ)
    (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2) :
    Subgroup.closure (Set.range u) = actualStabilizer CX CZ h ↔
      (∀ i, c i = 1) ∧ Submodule.span (ZMod 2) (Set.range g) = CX.prod CZ := by
  constructor
  · intro hcl
    have hc1 (i : ι) : c i = 1 := by
      have hm : u i ∈ actualStabilizer CX CZ h := by
        rw [← hcl]
        exact Subgroup.subset_closure ⟨i,rfl⟩
      obtain ⟨a,ha,b,hb,he⟩ := hm
      have hfix (f : cosetCode CX CZ) : c i • P (g i).1 (g i).2 f.val = f.val := by
        have hval : c i • P (g i).1 (g i).2 = P a b := by
          exact (hu i).symm.trans (congrArg Units.val he)
        change (c i • P (g i).1 (g i).2) f.val = f.val
        rw [hval]
        exact stabilizer_identity CX CZ a b ha hb f
      exact ((phase_fixes_code_iff CX CZ h (c i) (hc i) _ _).mp hfix).1
    have he (i : ι) : u i = pauliUnit (g i).1 (g i).2 := by
      apply Units.ext
      change (u i).val = P (g i).1 (g i).2
      rw [hu i, hc1 i, one_smul]
    refine ⟨hc1,span_eq_of_operator_closure CX CZ h g ?_⟩
    simpa only [funext he] using hcl
  · rintro ⟨hc1,hs⟩
    have he (i : ι) : u i = pauliUnit (g i).1 (g i).2 := by
      apply Units.ext
      change (u i).val = P (g i).1 (g i).2
      rw [hu i, hc1 i, one_smul]
    simpa only [funext he] using closure_mixed CX CZ h g hs

/-- The physical support-edge graph of every such arbitrarily indexed list
is the existing exact indexed binary graph, before any finite compression. -/
theorem physical_graph_eq {ι : Type*} (g : ι → Pauli n) (c : ι → ℂ)
    (hc : ∀ i, c i ≠ 0) (q r : Fin n) :
    (q ≠ r ∧ ∃ i, operatorNonidentityAt (c i • P (g i).1 (g i).2) q ∧
      operatorNonidentityAt (c i • P (g i).1 (g i).2) r) ↔
    (indexedGeneratorGraph g).Adj q r := phase_graph_invariant g c hc q r

/-- With actual matrix rows, physical generation proves the existing binary
stabilizer span equation; that equation is not an input to this theorem. -/
theorem physical_matrix_span {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth)) :
    Submodule.span F2 (Set.range g) = (CSSMatrices.toBinaryStabilizer HX HZ orth).stabilizer := by
  rw [CSSDistance.stabilizer_eq_prod_rowSpaces]
  exact ((physical_closure_iff _ _ (matrix_orthogonality HX HZ orth) g c hc u hu).mp hcl).2

/-- Every arbitrary actual physical generating list gives a core presentation
by retaining all distinct binary Pauli values, including every nonlocal row. -/
def presentationOfPhysical {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth)) :
    GeneratingPresentation (CSSMatrices.toBinaryStabilizer HX HZ orth) :=
  GeneratingPresentation.ofIndexed g (physical_matrix_span HX HZ orth g c hc u hu hcl)

theorem presentationOfPhysical_range {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth)) :
    Set.range (presentationOfPhysical HX HZ orth g c hc u hu hcl).generator = Set.range g :=
  GeneratingPresentation.ofIndexed_range g _

/-- Every actual operator-support edge is retained exactly by the finite value
compression, without any basis choice, degree bound or support restriction. -/
theorem presentationOfPhysical_graph_exact {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth))
    (q r : Fin n) :
    (q ≠ r ∧ ∃ i, operatorNonidentityAt (u i).val q ∧ operatorNonidentityAt (u i).val r) ↔
      (presentationOfPhysical HX HZ orth g c hc u hu hcl).graph.Adj q r := by
  change _ ↔ (GeneratingPresentation.ofIndexed g _).graph.Adj q r
  rw [GeneratingPresentation.ofIndexed_graph_eq]
  simpa only [hu] using physical_graph_eq g c hc q r

/-- The genuine common-support graph of the supplied actual operator list. -/
def physicalOperatorGraph {ι : Type*} (u : ι → OperatorUnits n) : SimpleGraph (Fin n) where
  Adj q r := q ≠ r ∧ ∃ i, operatorNonidentityAt (u i).val q ∧ operatorNonidentityAt (u i).val r
  symm := by
    constructor
    rintro q r ⟨hne,i,hq,hr⟩
    exact ⟨hne.symm,i,hr,hq⟩
  loopless := by constructor; intro q h; exact h.1 rfl

theorem presentationOfPhysical_graph_eq {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth)) :
    (presentationOfPhysical HX HZ orth g c hc u hu hcl).graph = physicalOperatorGraph u := by
  ext q r
  exact (presentationOfPhysical_graph_exact HX HZ orth g c hc u hu hcl q r).symm

/-- Thus every connected actual physical generating list belongs to the core
intrinsic-infimum domain, with exactly the same graph. -/
def admissibleOfPhysical {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth))
    (hconn : (physicalOperatorGraph u).Connected) :
    AdmissiblePresentation (CSSMatrices.toBinaryStabilizer HX HZ orth) where
  presentation := presentationOfPhysical HX HZ orth g c hc u hu hcl
  connected := by simpa only [presentationOfPhysical_graph_eq] using hconn

theorem admissibleOfPhysical_graph {xChecks zChecks : ℕ} {ι : Type*}
    (HX : Matrix (Fin xChecks) (Fin n) F2) (HZ : Matrix (Fin zChecks) (Fin n) F2)
    (orth : HX * HZ.transpose = 0) (g : ι → Pauli n) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u : ι → OperatorUnits n) (hu : ∀ i, (u i).val = c i • P (g i).1 (g i).2)
    (hcl : Subgroup.closure (Set.range u) = actualStabilizer
      (CSSDistance.rowSpace HX) (CSSDistance.rowSpace HZ) (matrix_orthogonality HX HZ orth))
    (hconn : (physicalOperatorGraph u).Connected) :
    (admissibleOfPhysical HX HZ orth g c hc u hu hcl hconn).graph = physicalOperatorGraph u :=
  presentationOfPhysical_graph_eq HX HZ orth g c hc u hu hcl
end
end CSSHilbert
