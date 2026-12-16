import Statements
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and nontriviality checks (TH-000242)

The witnesses instantiate the hypotheses of the theory card with positive
rate constants.  The principal witness has `k_N = k_PT = k_T = 1`, so
`Γ = 2`, `Y_T = 1/2`, and (with `k_r = 1/2`) the emitted-photon count is
`1/4`.  A second isotopologue with `k_PT = 2` shares `k_N = k_T = 1` and
has `Y_T = 2/3 > 1/2`, showing that the strict isotope comparison is
satisfied.  These checks show that the hypotheses are consistent and that
the main conclusions are not vacuous.
-/

namespace ESIPT

open ChemLean.Kernel Filter MeasureTheory

open scoped Topology

noncomputable section

/-- Principal concrete rate record: `k_N = k_PT = k_T = 1`. -/
def witnessParams : Params where
  k_N := 1
  k_PT := 1
  k_T := 1
  hN := by norm_num
  hPT := by norm_num
  hT := by norm_num

/-- Heavier-isotopologue concrete rate record: `k_N = 1`, `k_PT = 2`,
`k_T = 1`. -/
def witnessParamsH : Params where
  k_N := 1
  k_PT := 2
  k_T := 1
  hN := by norm_num
  hPT := by norm_num
  hT := by norm_num

/-- The witness rate record unpacks to positive rates. -/
theorem witness_params_rate_pos :
    0 < witnessParams.k_N ∧ 0 < witnessParams.k_PT ∧ 0 < witnessParams.k_T :=
  Params.rate_pos witnessParams

/-- Numerical branch yield of the principal witness. -/
theorem witness_branchYield : branchYield witnessParams = 1 / 2 := by
  norm_num [branchYield, Γ, witnessParams]

/-- Numerical branch yield of the heavier isotopologue witness. -/
theorem witness_branchYieldH : branchYield witnessParamsH = 2 / 3 := by
  norm_num [branchYield, Γ, witnessParamsH]

/-- Numerical emitted-photon count of the principal witness with
`N0 = 1` and `k_r = 1/2`. -/
theorem witness_photonCount :
    photonCount witnessParams 1 (1 / 2) = 1 / 4 := by
  norm_num [photonCount, branchYield, Γ, witnessParams]

/-- The isotope comparison theorem applied to the two concrete witnesses. -/
theorem witness_isotope_numeric :
    branchYield witnessParams < branchYield witnessParamsH := by
  have h := isotope_branchYield witnessParams witnessParamsH
    (by norm_num [witnessParams, witnessParamsH])
    (by norm_num [witnessParams, witnessParamsH])
    (by norm_num [witnessParams, witnessParamsH])
  simpa [branchYield, Γ, witnessParams, witnessParamsH] using h

/-- The main integrated-yield/photon-count theorem instantiated at the
principal witness, with both sides evaluated to nonzero rational values. -/
theorem witness_main_instance :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        witnessParams.k_PT * normalPop witnessParams 1 t) = 1 / 2 ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        (1 / 2) * tautomerPop witnessParams 1 t) = 1 / 4 := by
  have h := integrated_yield_and_photon_count witnessParams 1
    (by norm_num) (1 / 2) (by norm_num) (by norm_num [witnessParams])
    (by norm_num [Γ, witnessParams])
  constructor
  · have h1 := h.1
    rw [witness_branchYield] at h1
    simpa using h1
  · rw [h.2]
    exact witness_photonCount

/-- The tautomer population at `t = 1` for the principal witness is a
nontrivial positive difference of exponentials. -/
theorem witness_tautomerPop_one :
    tautomerPop witnessParams 1 1 = Real.exp (-1) - Real.exp (-2) := by
  simp [tautomerPop, Γ, witnessParams]
  norm_num

/-- Positivity of the witness tautomer population at `t = 1`. -/
theorem witness_tautomerPop_pos : 0 < tautomerPop witnessParams 1 1 := by
  rw [witness_tautomerPop_one]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))

/-- The population ODE theorem instantiated at the principal witness,
including the two initial conditions. -/
theorem witness_population_ode_instance :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => tautomerPop witnessParams 1 s)
      (witnessParams.k_PT * normalPop witnessParams 1 t -
        witnessParams.k_T * tautomerPop witnessParams 1 t) t) ∧
    normalPop witnessParams 1 0 = 1 ∧
    tautomerPop witnessParams 1 0 = 0 := by
  have h := population_ode witnessParams 1 (by norm_num)
    (by norm_num [Γ, witnessParams])
  exact ⟨h.2.1, by simpa using h.2.2.1, h.2.2.2⟩

/-- The eventual-decay theorem instantiated at the principal witness. -/
theorem witness_eventually_deriv_neg :
    ∀ᶠ t : ℝ in atTop,
      witnessParams.k_PT * normalPop witnessParams 1 t -
        witnessParams.k_T * tautomerPop witnessParams 1 t < 0 :=
  tautomerPop_eventually_deriv_neg witnessParams 1 (by norm_num)
    (by norm_num [Γ, witnessParams])

/-- The formation-then-decay theorem instantiated at the principal witness. -/
theorem witness_formation_then_decay_instance :
    tautomerPop witnessParams 1 0 = 0 ∧
    (∀ t : ℝ, 0 < t → 0 < tautomerPop witnessParams 1 t) ∧
    Tendsto (fun t : ℝ => tautomerPop witnessParams 1 t) atTop (𝓝 0) ∧
    HasDerivAt (fun s : ℝ => tautomerPop witnessParams 1 s)
      (witnessParams.k_PT * 1) 0 ∧
    0 < witnessParams.k_PT * 1 :=
  tautomerPop_formation_then_decay witnessParams 1
    (by norm_num) (by norm_num [Γ, witnessParams])

end

end ESIPT
