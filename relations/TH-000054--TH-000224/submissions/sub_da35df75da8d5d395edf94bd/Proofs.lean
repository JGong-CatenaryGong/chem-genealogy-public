import Statements

/-!
# ChemRelation — proofs

The LCAO-side proofs use the left theorem `stationary_iff_secular` and test
dual vectors supported on one coordinate; the SGM-side squared gradient is
definitionally the same sum of squares as `residualSq`.
-/

noncomputable section

namespace ChemRelation

open scoped BigOperators
open LCAO SGM

/-- LCAO's dual-test stationarity is equivalent to vanishing of its real
residual vector. -/
theorem lcStationaryZero : lcStationaryZeroStatement := by
  intro n r
  constructor
  · intro h
    funext μ
    simpa [ite_mul] using h (fun ν => if ν = μ then (1 : ℝ) else 0)
  · intro h w
    simpa [LCAO.Stationary, h]

/-- The common squared residual norm vanishes exactly at LCAO stationarity. -/
theorem residualSqZero : residualSqZeroStatement := by
  intro n r
  rw [lcStationaryZero]
  constructor
  · intro h
    funext i
    have hterm : r i ^ 2 = 0 := by
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin n))) (f := fun i => r i ^ 2)
        (fun i _ => sq_nonneg (r i))).mp h
      exact hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hterm
  · intro h
    simp [residualSq, h]

/-- LCAO stationarity of the residual vector is exactly its secular equation. -/
theorem lcSecularStationary : lcSecularStationaryStatement := by
  intro n H S E c
  exact LCAO.stationary_iff_secular H S E c

/-- SGM's squared gradient is the common squared residual norm. -/
theorem sgmSquaredGradient : sgmSquaredGradientStatement := by
  intro K M κ
  rfl

/-- Stationarity of the SGM gradient vector in the LCAO dual-test sense is
equivalent to the SCF condition. -/
theorem sgmStationaryZero : sgmStationaryZeroStatement := by
  intro K M κ
  have h1 : LCAO.Stationary (M.G κ) ↔ residualSq (M.G κ) = 0 :=
    (residualSqZero K (M.G κ)).symm
  have h2 : residualSq (M.G κ) = 0 ↔ SGM.gradSq M κ = 0 := by
    rw [← sgmSquaredGradient K M κ]
  exact h1.trans (h2.trans (SGM.gradSq_eq_zero_iff M κ))

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨lcStationaryZero, residualSqZero, lcSecularStationary, sgmSquaredGradient,
    sgmStationaryZero⟩

/-- Concrete witness distinguishing the two parameter spaces and showing both
zero and nonzero stationarity residuals. -/
theorem witness : witnessStatement := by
  have hlcSec : LCAO.Stationary (LCAO.residual (fun _ _ : Fin 1 => (6 : ℝ))
      (fun _ _ => 2) 3 (fun _ => 1)) := by
    apply (LCAO.stationary_iff_secular ..).2
    intro μ
    norm_num [LCAO.residual, Fin.sum_univ_one]
  have hlcNot : ¬ LCAO.Stationary (LCAO.residual (fun _ _ : Fin 1 => (6 : ℝ))
      (fun _ _ => 2) 2 (fun _ => 1)) := by
    intro h
    have hμ := (LCAO.stationary_iff_secular ..).1 h 0
    norm_num [LCAO.residual, Fin.sum_univ_one] at hμ
  have hG0 : SGM.gradSq SGM.minModel 0 = 0 := by
    simp [SGM.gradSq, SGM.minModel, SGM.quadModel, SGM.quadG]
  have hG1 : SGM.gradSq SGM.minModel 1 = 1 := by
    simp [SGM.gradSq, SGM.minModel, SGM.quadModel, SGM.quadG]
  have hSgmZero : LCAO.Stationary (SGM.minModel.G 0) := by
    apply (lcStationaryZero 1 (SGM.minModel.G 0)).mpr
    funext i
    simp [SGM.minModel, SGM.quadModel, SGM.quadG]
  have hSgmNot : ¬ LCAO.Stationary (SGM.minModel.G 1) := by
    intro h
    have hzero := (lcStationaryZero 1 (SGM.minModel.G 1)).mp h
    have hcoord := congrFun hzero 0
    simp [SGM.minModel, SGM.quadModel, SGM.quadG] at hcoord
  exact ⟨hlcSec, hlcNot, hG0, hG1, hSgmZero, hSgmNot⟩

end ChemRelation
