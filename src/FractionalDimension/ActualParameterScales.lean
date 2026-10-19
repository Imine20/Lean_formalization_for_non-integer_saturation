import FractionalDimension.GammaConstructionInputs
import FractionalDimension.DistanceMinimum
import FractionalDimension.SaturationScales
import Mathlib.Analysis.Asymptotics.Theta

/-! Actual ordinary mixed-Pauli minimum and all-index parameter consequences.
The distance used below is the finite attained minimum, not a certified lower sequence. -/
namespace FractionalDimension.ActualParameterScales
open GammaConstructionData CarrierGeometry CarrierRouter KPConstructionRows
open TannerSubdivision KPLocalRows Filter
open scoped Classical
set_option maxHeartbeats 1600000

/-- The existing actual finite minimum over all mixed ordinary logical Paulis. -/
noncomputable def distance (C : StabilizerFamily) (h : ∀ m, (C.code m).HasLogical)
    (m : ℕ) : ℕ := (C.code m).ordinaryDistance (h m)

/-- Six fixed positive coefficients, with inequalities at every family index. -/
def SixBounds (C : StabilizerFamily) (beta : ℝ)
    (h : ∀ m, (C.code m).HasLogical) (L : ℕ → ℝ) : Prop :=
  ∃ an Bn ak Bk ad Bd : ℝ,
    0 < an ∧ 0 < Bn ∧ 0 < ak ∧ 0 < Bk ∧ 0 < ad ∧ 0 < Bd ∧
    ∀ m : ℕ,
      an*(L m)^beta ≤ (C.n m : ℝ) ∧ (C.n m : ℝ) ≤ Bn*(L m)^beta ∧
      ak*(L m)^(beta-2) ≤ ((C.code m).encodedQubits : ℝ) ∧
      ((C.code m).encodedQubits : ℝ) ≤ Bk*(L m)^(beta-2) ∧
      ad*(L m)^(beta-1) ≤ (distance C h m : ℝ) ∧
      (distance C h m : ℝ) ≤ Bd*(L m)^(beta-1)

/-- Positive all-index scalar bounds imply Mathlib's genuine asymptotic Theta. -/
theorem theta_of_positive_bounds (f g : ℕ → ℝ) (a B : ℝ) (ha : 0 < a)
    (hf : ∀ m, 0 ≤ f m) (hg : ∀ m, 0 ≤ g m)
    (hlo : ∀ m, a*g m ≤ f m) (hhi : ∀ m, f m ≤ B*g m) :
    Asymptotics.IsTheta atTop f g := by
  constructor
  · apply Asymptotics.IsBigO.of_bound B
    exact Eventually.of_forall fun m => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf m), abs_of_nonneg (hg m)] using hhi m
  · apply Asymptotics.isBigO_iff''.mpr
    refine ⟨a,ha,Eventually.of_forall fun m => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf m), abs_of_nonneg (hg m)] using hlo m

/-- Everything here is a conclusion about actual n, rank dimension and minimum d. -/
structure Consequences (C : StabilizerFamily) (beta : ℝ)
    (h : ∀ m, (C.code m).HasLogical) (L : ℕ → ℝ) : Prop where
  length_pos : ∀ m, 0 < L m
  length_tendsto : Tendsto L atTop atTop
  six_bounds : SixBounds C beta h L
  attained : ∀ m, ∃ p : Pauli (C.n m), (C.code m).Logical p ∧
    pauliWeight p = distance C h m
  distance_pos : ∀ m, 0 < distance C h m
  size_theta : Asymptotics.IsTheta atTop (fun m => (C.n m : ℝ)) (fun m => (L m)^beta)
  dimension_theta : Asymptotics.IsTheta atTop (fun m => ((C.code m).encodedQubits : ℝ))
    (fun m => (L m)^(beta-2))
  distance_theta : Asymptotics.IsTheta atTop (fun m => (distance C h m : ℝ))
    (fun m => (L m)^(beta-1))
  saturation : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ m,
    A*(C.n m : ℝ) ≤ ((C.code m).encodedQubits : ℝ)*(distance C h m : ℝ)^(2/(beta-1)) ∧
    ((C.code m).encodedQubits : ℝ)*(distance C h m : ℝ)^(2/(beta-1)) ≤ B*(C.n m : ℝ)
  saturation_theta : Asymptotics.IsTheta atTop
    (fun m => ((C.code m).encodedQubits : ℝ)*(distance C h m : ℝ)^(2/(beta-1)))
    (fun m => (C.n m : ℝ))

/-- Scalar assembly of actual minima; used after all six bounds are proved. -/
theorem consequences_of_six_bounds (C : StabilizerFamily) (beta : ℝ)
    (h : ∀ m, (C.code m).HasLogical) (L : ℕ → ℝ) (hb : 2 < beta)
    (hL : ∀ m, 0 < L m) (hLt : Tendsto L atTop atTop) (hbounds : SixBounds C beta h L) :
    Consequences C beta h L := by
  obtain ⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hall⟩ := hbounds
  have hs (m : ℕ) := SaturationScales.saturation_from_six_parameter_bounds beta (L m)
    (C.n m) ((C.code m).encodedQubits) (distance C h m) an Bn ak Bk ad Bd
    hb (hL m) han hBn hak hBk had hBd (hall m).1 (hall m).2.1
    (hall m).2.2.1 (hall m).2.2.2.1 (hall m).2.2.2.2.1 (hall m).2.2.2.2.2
  refine ⟨hL,hLt,⟨an,Bn,ak,Bk,ad,Bd,han,hBn,hak,hBk,had,hBd,hall⟩,
    fun m => (C.code m).ordinaryDistance_attained (h m),
    fun m => (C.code m).ordinaryDistance_pos (h m),?_,?_,?_,?_,?_⟩
  · exact theta_of_positive_bounds _ _ an Bn han (fun m => Nat.cast_nonneg _)
      (fun m => Real.rpow_nonneg (hL m).le _) (fun m => (hall m).1) (fun m => (hall m).2.1)
  · exact theta_of_positive_bounds _ _ ak Bk hak (fun m => Nat.cast_nonneg _)
      (fun m => Real.rpow_nonneg (hL m).le _) (fun m => (hall m).2.2.1) (fun m => (hall m).2.2.2.1)
  · exact theta_of_positive_bounds _ _ ad Bd had (fun m => Nat.cast_nonneg _)
      (fun m => Real.rpow_nonneg (hL m).le _) (fun m => (hall m).2.2.2.2.1)
      (fun m => (hall m).2.2.2.2.2)
  · exact ⟨ak*ad^(2/(beta-1))/Bn,Bk*Bd^(2/(beta-1))/an,by positivity,by positivity,hs⟩
  · exact theta_of_positive_bounds _ _ (ak*ad^(2/(beta-1))/Bn) (Bk*Bd^(2/(beta-1))/an)
      (by positivity) (fun m => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun m => Nat.cast_nonneg _) (fun m => (hs m).1) (fun m => (hs m).2)

/-- Physical upper bound from a true logical lift, on the same actual quotient. -/
theorem physical_minimum_upper {D : ℕ} (W : Witness D)
    {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a b : Fin (1024*D) → G) (invI invJ : Fin (1024*D)≃Fin (1024*D))
    (L : ℕ) (hodd : L%2=1)
    (h : (subdividedCode a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B L hodd).HasLogical) :
    ((subdividedCode a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B L hodd).ordinaryDistance h : ℝ) ≤
      (((393216*D^2+1)*(1024*D)^2 : ℕ) : ℝ)*(Fintype.card G : ℝ)*(L : ℝ) := by
  obtain ⟨p,hp,hwt⟩ := W.physical_upper_witness a b invI invJ L hodd
  have hu := (BinaryStabilizer.ordinaryDistance_le_weight _ h p hp).trans hwt
  have hn : (subdividedCode a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
      W.rows.orthogonal_A W.rows.orthogonal_B L hodd).ordinaryDistance h ≤
      ((393216*D^2+1)*(1024*D)^2)*Fintype.card G*L := by
    calc
      _ ≤ (393216*D^2+1)*L*Fintype.card (TannerSeed.Face G (Fin (1024*D)) (Fin (1024*D))) := hu
      _ = _ := by rw [TannerSeed.face_card]; simp only [Fintype.card_fin]; ring
  exact_mod_cast hn

/-- All six actual bounds derived from the recipe, genuine rank estimates,
actual logical upper witness and a certified lower sequence. No six-bound
certificate is assumed. The displayed ceiling is used only as a lower bound. -/
theorem actual_six_bounds {beta : ℝ} (hb : 2 < beta) (R : Recipe beta)
    (D : ℕ) (W : Witness D)
    (a b : (m : ℕ) → Fin (1024*D) → IntegralSheet R.ell (R.S m))
    (invI invJ : Fin (1024*D)≃Fin (1024*D))
    (density : ℝ) (hdensity : 0 < density)
    (construction : ConstructionInputs (ConcreteFamily.actualFamily R.S R.ell a b invI invJ
      W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B) beta)
    (hformula : construction.distance = fun m =>
      ⌈density*(Fintype.card (IntegralSheet R.ell (R.S m)) : ℝ)*((R.S m).length : ℝ)⌉₊) :
    SixBounds _ beta construction.has_logical (fun m => ((R.S m).length : ℝ)) := by
  let C := ConcreteFamily.actualFamily R.S R.ell a b invI invJ W.rows.u W.rows.v W.rows.r W.rows.z
    W.rows.orthogonal_A W.rows.orthogonal_B
  let i0 : Fin (1024*D) := ⟨0,by have := W.positive; omega⟩
  let nu : ℕ := 8*Fintype.card (Fin (1024*D))*Fintype.card (Fin (1024*D))*
    Fintype.card (Fin (Module.finrank F2 W.CA))*Fintype.card (Fin (Module.finrank F2 W.CB))*
    Fintype.card (Fin (Module.finrank F2 (GKDistance.binaryDual W.CA)))*
    Fintype.card (Fin (Module.finrank F2 (GKDistance.binaryDual W.CB)))
  let H : ℕ := (393216*D^2+1)*(1024*D)^2
  have hD : 0 < D := by have := W.positive; omega
  have hnu : (0 : ℝ) < nu := by
    dsimp only [nu]
    simp only [Fintype.card_fin,W.dimension_A,W.dimension_B,W.dual_dimension_A,W.dual_dimension_B]
    positivity
  have hH : (0 : ℝ) < H := by dsimp only [H]; positivity
  have hklo : (0 : ℝ) < (512*D : ℕ)^2 := by positivity
  have hkhi : (0 : ℝ) < (1024*D : ℕ)^2 := by positivity
  obtain ⟨a0,A0,ha0,hA0,hcomp⟩ := R.group_scale_comparison hb
  refine ⟨a0,(nu : ℝ)*A0,((512*D : ℕ)^2 : ℝ)*a0,((1024*D : ℕ)^2 : ℝ)*A0,
    density*a0,(H : ℝ)*A0,ha0,mul_pos hnu hA0,mul_pos hklo ha0,mul_pos hkhi hA0,
    mul_pos hdensity ha0,mul_pos hH hA0,?_⟩
  intro m
  let M : ℝ := Fintype.card (IntegralSheet R.ell (R.S m))
  let l : ℝ := (R.S m).length
  have hl : 0 < l := by dsimp only [l]; exact_mod_cast (R.S m).length_pos
  have hcard := ConcreteFamily.actualFamily_n_card_bounds R.S R.ell a b invI invJ
    W.rows.u W.rows.v W.rows.r W.rows.z W.rows.orthogonal_A W.rows.orthogonal_B
    W.rows.u_full W.rows.v_full W.rows.r_full W.rows.z_full i0 i0 m
  have hnlo : M*l^2 ≤ (C.n m : ℝ) := by dsimp only [M,l,C]; exact_mod_cast hcard.1
  have hnhi : (C.n m : ℝ) ≤ (nu : ℝ)*M*l^2 := by dsimp only [M,l,C,nu]; exact_mod_cast hcard.2
  have hk := W.physical_encodedQubits_bounds (a m) (b m) invI invJ (R.S m).length
    (SubdivisionStarGraph.length_mod_two (R.S m))
  have hklo' : M*((512*D : ℕ)^2 : ℝ) ≤ ((C.code m).encodedQubits : ℝ) := by dsimp only [M,C]; exact_mod_cast hk.1
  have hkhi' : ((C.code m).encodedQubits : ℝ) ≤ M*((1024*D : ℕ)^2 : ℝ) := by dsimp only [M,C]; exact_mod_cast hk.2
  have hdlo : density*M*l ≤ (distance C construction.has_logical m : ℝ) := by
    have hh := (C.code m).distanceAtLeast_iff_le_ordinaryDistance (construction.has_logical m) (construction.distance m)
    have hc : construction.distance m ≤ distance C construction.has_logical m :=
      hh.mp (construction.distance_certified m)
    have hceil : density*M*l ≤ (construction.distance m : ℝ) := by
      rw [hformula]
      exact Nat.le_ceil _
    exact hceil.trans (by exact_mod_cast hc)
  have hdhi : (distance C construction.has_logical m : ℝ) ≤ (H : ℝ)*M*l :=
    physical_minimum_upper W (a m) (b m) invI invJ (R.S m).length
      (SubdivisionStarGraph.length_mod_two (R.S m)) (construction.has_logical m)
  have hp : l^(beta-2)*l^2=l^beta := by
    rw [← Real.rpow_natCast,← Real.rpow_add hl]
    congr 1
    norm_num
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      a0*l^beta = (a0*l^(beta-2))*l^2 := by rw [← hp]; ring
      _ ≤ M*l^2 := mul_le_mul_of_nonneg_right (hcomp m).1 (sq_nonneg l)
      _ ≤ (C.n m : ℝ) := hnlo
  · exact hnhi.trans (ConstructionScales.group_count_size_scale M l beta A0 nu hl hnu.le (hcomp m).2)
  · calc
      (((512*D : ℕ)^2 : ℝ)*a0)*l^(beta-2) = (a0*l^(beta-2))*((512*D : ℕ)^2 : ℝ) := by ring
      _ ≤ M*((512*D : ℕ)^2 : ℝ) := mul_le_mul_of_nonneg_right (hcomp m).1 hklo.le
      _ ≤ _ := hklo'
  · calc
      _ ≤ M*((1024*D : ℕ)^2 : ℝ) := hkhi'
      _ ≤ (A0*l^(beta-2))*((1024*D : ℕ)^2 : ℝ) := mul_le_mul_of_nonneg_right (hcomp m).2 hkhi.le
      _ = _ := by ring
  · exact (ConstructionScales.group_count_distance_scale M l beta a0 density hl hdensity.le (hcomp m).1).trans hdlo
  · have hu : M*l ≤ A0*l^(beta-1) := by
      have he : (A0*l^(beta-2))*l = A0*l^(beta-1) := by
        calc
          (A0*l^(beta-2))*l = A0*(l^(beta-2)*l^(1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = A0*l^((beta-2)+1) := by rw [← Real.rpow_add hl]
          _ = A0*l^(beta-1) := by congr 1; ring
      rw [← he]
      exact mul_le_mul_of_nonneg_right (hcomp m).2 hl.le
    calc
      _ ≤ (H : ℝ)*M*l := hdhi
      _ = (H : ℝ)*(M*l) := by ring
      _ ≤ (H : ℝ)*(A0*l^(beta-1)) := mul_le_mul_of_nonneg_left hu hH.le
      _ = _ := by ring

end FractionalDimension.ActualParameterScales