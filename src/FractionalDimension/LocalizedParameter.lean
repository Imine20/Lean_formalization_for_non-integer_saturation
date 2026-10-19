import FractionalDimension.CorrectableDimension
import FractionalDimension.LocalizedBalls
import FractionalDimension.LocalizedPacking
import FractionalDimension.JunctionAverage
import FractionalDimension.LocalizedPartition

/-! The localized stabilizer parameter proposition, with its exact coefficient.
All inputs are the manuscript's genuine finite-code and local graph conditions.
The random-radius, partition, cleaning and dimension conclusions are proved. -/

namespace FractionalDimension.LocalizedBound

variable {n : ℕ}

theorem partition_ball_eq (G : SimpleGraph (Fin n)) (q : Fin n) (r : ℕ) :
    LocalizedPartition.ball G q r = ball G q r := rfl

theorem junction_eq_partition {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → Fin n → ℕ) {R : ℕ} (ω : I → Fin R) :
    JunctionAverage.junction d ω =
      LocalizedPartition.regionJ d (JunctionAverage.radius ω) := by
  classical
  ext v
  simp [JunctionAverage.junction, LocalizedPartition.regionJ,
    LocalizedPartition.Junction, JunctionAverage.shifts, JunctionAverage.PairEvent]

/-- The integer-radius localized parameter bound for every full stabilizer
generating representation, including nonlocal, redundant and high-weight rows. -/
theorem localized_parameter_bound {C : BinaryStabilizer n}
    (P : GeneratingPresentation C) (hconn : P.graph.Connected)
    (d R : ℕ) (hd : C.DistanceAtLeast d) (hd1 : 1 < d) (hR : 6 ≤ R)
    (beta cb Cb Cs : ℝ) (hbeta : 1 < beta)
    (hcb : 0 < cb) (hCb : 0 < Cb) (hCs : 0 < Cs)
    (hlower : ∀ q t, 1 ≤ t → t ≤ 6*R →
      cb*(t:ℝ)^beta ≤ ((ball P.graph q t).card : ℝ))
    (hupper : ∀ q t, 1 ≤ t → t ≤ 6*R →
      ((ball P.graph q t).card : ℝ) ≤ Cb*(t:ℝ)^beta)
    (hsphere : ∀ q s, 1 ≤ s → s ≤ 2*R →
      ((sphere P.graph q s).card : ℝ) ≤ Cs*(s:ℝ)^(beta-1))
    (hsmall : Cs*(2*(R:ℝ))^(beta-1) < (d:ℝ)) :
    (C.encodedQubits : ℝ) ≤
      3*(⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)*
        ((⌈(Cb/cb)*(9:ℝ)^beta⌉₊ : ℝ)-1)*(n:ℝ)/(R:ℝ)^2 := by
  classical
  obtain ⟨Z, hsep, hcover⟩ := exists_separated_cover P.graph R
  let I := ↥Z
  let x : I → Fin n := fun i => i.val
  let dist : I → Fin n → ℕ := fun i v => P.graph.dist (x i) v
  let M : ℕ := ⌈(Cb/cb)*(9:ℝ)^beta⌉₊
  have hoverlap : ∀ v, (JunctionAverage.relevant dist R v).card ≤ M := by
    intro v
    let f : ↥(JunctionAverage.relevant dist R v) →
        ↥(relevantCenters P.graph Z R v) := fun i =>
      ⟨i.val.val, by
        have hi := (Finset.mem_filter.mp i.property).2
        apply Finset.mem_filter.mpr
        refine ⟨i.val.property, ?_⟩
        simpa only [dist, x, SimpleGraph.dist_comm] using hi⟩
    have hinj : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥(relevantCenters P.graph Z R v) => z.val) hij
    have hcard := Fintype.card_le_of_injective f hinj
    have hle : (JunctionAverage.relevant dist R v).card ≤
        (relevantCenters P.graph Z R v).card := by simpa using hcard
    exact hle.trans (relevantCenters_card_bound P.graph hconn R hR beta cb Cb
      (by linarith) hcb hCb hlower hupper Z hsep v)
  obtain ⟨ω, hω⟩ := JunctionAverage.exists_junction_bound dist R M (by omega) hoverlap
  have hballAll : ∀ q r, r ≤ 2*R → C.Correctable (ball P.graph q r) := by
    apply correctable_ball_of_sphere_power_bound P hconn d (2*R) hd hd1
      Cs (beta-1) hCs.le (by linarith) hsphere
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsmall
  have htpos : ∀ i : I, 0 < JunctionAverage.radius ω i := by
    intro i
    unfold JunctionAverage.radius
    omega
  have hstrict : ∀ v, ∃ i : I,
      P.graph.dist (x i) v < JunctionAverage.radius ω i := by
    intro v
    obtain ⟨z, hz, hdist⟩ := hcover v
    refine ⟨⟨z,hz⟩, ?_⟩
    change P.graph.dist z v < R+1+(ω ⟨z,hz⟩).val
    omega
  have htball : ∀ i : I, C.Correctable
      (LocalizedPartition.ball P.graph (x i) (JunctionAverage.radius ω i)) := by
    intro i
    rw [partition_ball_eq]
    apply hballAll
    have hi := (ω i).isLt
    unfold JunctionAverage.radius
    omega
  obtain ⟨A, B, J, _, _, hJ, hpart, hAB, hAJ, hBJ, hA, hB⟩ :=
    LocalizedPartition.localized_correctable_tripartition
      P hconn x (JunctionAverage.radius ω) htpos hstrict htball
  have hdim := C.correctable_tripartition_dimension_bound A B J hA hB hAB hAJ hBJ hpart
  have hJeq : J = JunctionAverage.junction dist ω :=
    hJ.trans (junction_eq_partition dist ω).symm
  calc
    (C.encodedQubits : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hdim
    _ = ((JunctionAverage.junction dist ω).card : ℝ) := by rw [hJeq]
    _ ≤ _ := by simpa only [Fintype.card_fin, M] using hω

end FractionalDimension.LocalizedBound