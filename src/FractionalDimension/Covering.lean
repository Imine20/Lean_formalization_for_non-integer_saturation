import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic

/-!
# Uniform Assouad covering for finite connected graph families

The constant precedes every family index, center, and pair of positive real
radii. There are no degree, generator-weight, incidence, or geometry filters.
The finite-center formulation is equivalent to bounding the least covering
number. Connectedness is explicit because `SimpleGraph.dist` uses zero for
unreachable pairs. The dimension takes values in `EReal`; an empty set of
admissible exponents has infimum `top`, representing infinite dimension.
-/

namespace FractionalDimension

/-- Every original presentation graph is finite, nonempty, and connected. -/
def ConnectedFamily (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) : Prop :=
  ∀ m, (G m).Connected

/-- A genuine uniform all-scale Assouad upper-cover predicate. -/
def UniformCover (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) (s : ℝ) : Prop :=
  ConnectedFamily n G ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (q : Fin (n m)) (r R : ℝ), 0 < r → r < R →
      ∃ Z : Finset (Fin (n m)),
        (∀ v, ((G m).dist q v : ℝ) ≤ R →
          ∃ z ∈ Z, ((G m).dist z v : ℝ) ≤ r) ∧
        (Z.card : ℝ) ≤ C * (R / r) ^ s

/-- Real admissible exponents lifted into an extended complete lattice. -/
def coveringExponents (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) : Set EReal :=
  {d | ∃ s : ℝ, UniformCover n G s ∧ d = (s : EReal)}

/-- Uniform-family Assouad dimension, including infinite-dimensional families. -/
noncomputable def AssouadDim (n : ℕ → ℕ)
    (G : (m : ℕ) → SimpleGraph (Fin (n m))) : EReal :=
  sInf (coveringExponents n G)

/-- Increasing the exponent preserves the same covering constant. -/
theorem UniformCover.mono {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s t : ℝ}
    (h : UniformCover n G s) (hst : s ≤ t) : UniformCover n G t := by
  rcases h with ⟨hconn, C, hC, hcover⟩
  refine ⟨hconn, C, hC, ?_⟩
  intro m q r R hr hrR
  obtain ⟨Z, hZ, hcard⟩ := hcover m q r R hr hrR
  refine ⟨Z, hZ, hcard.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le _ hst
  exact (one_lt_div hr).mpr hrR |>.le

/-- An actual covering bound gives an upper bound on the infimum dimension. -/
theorem AssouadDim_le_of_cover {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) : AssouadDim n G ≤ (s : EReal) := by
  exact sInf_le ⟨s, h, rfl⟩

/-- Lower bounds on every admissible exponent bound the infimum, even when
there are no admissible exponents or the infimum is not attained. -/
theorem le_AssouadDim_of_exponents {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {b : ℝ}
    (h : ∀ s : ℝ, UniformCover n G s → b ≤ s) :
    (b : EReal) ≤ AssouadDim n G := by
  apply le_sInf
  rintro d ⟨s, hs, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h s hs)

/-- If no exponent between one and `b` is possible, monotonicity rules out
all exponents below `b`; no assertion at an unattained endpoint is needed. -/
theorem le_AssouadDim_of_no_small_exponent {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {b : ℝ}
    (hb : 1 < b)
    (hno : ∀ s : ℝ, 1 < s → s < b → ¬ UniformCover n G s) :
    (b : EReal) ≤ AssouadDim n G := by
  apply le_AssouadDim_of_exponents
  intro s hs
  by_contra hbs
  have hsb : s < b := lt_of_not_ge hbs
  obtain ⟨t, ht, htb⟩ := exists_between (max_lt hb hsb)
  have h1t : 1 < t := (le_max_left 1 s).trans_lt ht
  have hst : s ≤ t := ((le_max_right 1 s).trans_lt ht).le
  exact hno t h1t htb (hs.mono hst)

/-- The closed unit ball as a finite vertex set. -/
noncomputable def unitBall {n : ℕ → ℕ}
    (G : (m : ℕ) → SimpleGraph (Fin (n m)))
    (m : ℕ) (q : Fin (n m)) : Finset (Fin (n m)) := by
  classical
  exact Finset.univ.filter (fun v => ((G m).dist q v : ℝ) ≤ 1)

/-- A cover of dimension `s` forces uniformly bounded unit balls. This is
proved from the microscopic radii and is not a condition on presentations. -/
theorem UniformCover.unitBall_card_bound {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ D : ℝ, 0 < D ∧
      ∀ m q, ((unitBall G m q).card : ℝ) ≤ D := by
  classical
  rcases h with ⟨hconn, C, hC, hcover⟩
  refine ⟨C * (3 : ℝ) ^ s, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) s), ?_⟩
  intro m q
  obtain ⟨Z, hZ, hcard⟩ := hcover m q (1 / 3) 1 (by norm_num) (by norm_num)
  have hsubset : unitBall G m q ⊆ Z := by
    intro v hv
    have hvball : ((G m).dist q v : ℝ) ≤ 1 := by
      simpa [unitBall] using hv
    obtain ⟨z, hz, hzv⟩ := hZ v hvball
    have hdistlt : (G m).dist z v < 1 := by
      exact_mod_cast (show ((G m).dist z v : ℝ) < 1 by linarith)
    have hzero : (G m).dist z v = 0 := by omega
    have hzeq : z = v := (hconn m).dist_eq_zero_iff.mp hzero
    simpa [hzeq] using hz
  have hcards : ((unitBall G m q).card : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  calc
    ((unitBall G m q).card : ℝ) ≤ (Z.card : ℝ) := hcards
    _ ≤ C * (3 : ℝ) ^ s := by norm_num at hcard ⊢; exact hcard

/-- The ordinary finite-graph degree, with classical decidability internal. -/
noncomputable def graphDegree {n : ℕ → ℕ}
    (G : (m : ℕ) → SimpleGraph (Fin (n m)))
    (m : ℕ) (q : Fin (n m)) : ℕ := by
  classical
  exact (G m).degree q
/-- Uniform degree boundedness is a consequence of finite all-scale cover
bounds; arbitrary repeated generator occurrences are still unrestricted. -/
theorem UniformCover.degree_bound {n : ℕ → ℕ}
    {G : (m : ℕ) → SimpleGraph (Fin (n m))} {s : ℝ}
    (h : UniformCover n G s) :
    ∃ D : ℝ, 0 < D ∧ ∀ m q, (graphDegree G m q : ℝ) ≤ D := by
  classical
  obtain ⟨D, hD, hunit⟩ := h.unitBall_card_bound
  refine ⟨D, hD, ?_⟩
  intro m q
  have hsubset : (G m).neighborFinset q ⊆ unitBall G m q := by
    intro v hv
    have hadj : (G m).Adj q v := by simpa using hv
    have hdist : (G m).dist q v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    simp [unitBall, hdist]
  have hcard := Finset.card_le_card hsubset
  have hdegree : (graphDegree G m q : ℝ) ≤ ((unitBall G m q).card : ℝ) := by
    have hnat : graphDegree G m q ≤ (unitBall G m q).card := by
      simpa only [graphDegree, SimpleGraph.degree] using hcard
    exact_mod_cast hnat
  exact hdegree.trans (hunit m q)

end FractionalDimension