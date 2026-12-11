import Statements

/-!
# Proofs: concrete witness and underdetermination

All proofs below are conditional on the explicitly declared candidate bridge
`ChemRelation.Bridge`.  The witness uses a genuine Slater–Condon one-substitution
matrix element (`witnessData.coupling = 1`) and two Landau–Zener models with the
same coupling but different sweep slopes.
-/

namespace ChemRelation

open Finset

/-- The concrete Slater–Condon data have off-diagonal coupling `1`. -/
theorem witnessCoupling : witnessData.coupling = 1 := by
  have h := SCOND.me_oneSubst (h := hWitness) (w := wWitness) (p := 0) (q := 1)
    (S := ({0} : Finset (Fin 2))) (by simp) (by simp) hWitness_symm wWitness_symm
  simp only [SCONDTwoLevel.coupling, witnessData]
  rw [h]
  simp [hWitness, SCOND.wbar, wWitness]

/-- A Landau–Zener witness with `V = 1`, `α = 1`, `ℏ = 1`. -/
def fastModel : LZ.LandauZenerModel :=
  { V := 1, α := 1, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

/-- A second Landau–Zener witness with the same `V = 1` but `α = 2`. -/
def slowModel : LZ.LandauZenerModel :=
  { V := 1, α := 2, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

/-- The candidate bridge holds for the fast model. -/
theorem bridge_fast : Bridge fastModel witnessData := by
  unfold Bridge
  rw [witnessCoupling]
  rfl

/-- The candidate bridge holds for the slow model. -/
theorem bridge_slow : Bridge slowModel witnessData := by
  unfold Bridge
  rw [witnessCoupling]
  rfl

/-- The two models have the same bridged coupling but strictly different
diabatic survival probabilities. -/
theorem survival_ne : fastModel.diabaticSurvival ≠ slowModel.diabaticSurvival := by
  intro h
  have he : fastModel.exponent = slowModel.exponent := by
    have := Real.exp_injective h
    simpa [LZ.LandauZenerModel.diabaticSurvival] using this
  have h1 : fastModel.exponent = 2 * Real.pi := by
    show 2 * Real.pi * (1 : ℝ) ^ 2 / (1 * |(1 : ℝ)|) = 2 * Real.pi
    norm_num
  have h2 : slowModel.exponent = Real.pi := by
    show 2 * Real.pi * (1 : ℝ) ^ 2 / (1 * |(2 : ℝ)|) = Real.pi
    norm_num
  rw [h1, h2] at he
  have hpi : Real.pi = 0 := by linarith
  exact Real.pi_ne_zero hpi

/-- No function of the bridged coupling alone determines the Landau–Zener
survival probability: the sweep slope and `ℏ` are independent data. -/
theorem no_function_of_coupling :
    ¬ ∃ F : ℝ → ℝ, ∀ (c : ℝ) (M : LZ.LandauZenerModel),
      M.V = c → M.diabaticSurvival = F c := by
  rintro ⟨F, hF⟩
  have h1 : fastModel.diabaticSurvival = F 1 := hF 1 fastModel rfl
  have h2 : slowModel.diabaticSurvival = F 1 := hF 1 slowModel rfl
  exact survival_ne (h1.trans h2.symm)

/-- The zero-coupling boundary is forced by the Landau–Zener zero-coupling
theorems once the bridge fixes `V = 0`. -/
theorem zeroCouplingBoundary : ZeroCouplingBoundary := by
  intro R M hBridge hZero
  have hV : M.V = 0 := by
    rw [hBridge, hZero]
  exact ⟨(LZ.diabaticSurvival_eq_one_iff M).mpr hV,
    (LZ.adiabaticSurvival_eq_zero_iff M).mpr hV⟩

/-- Main witness: the bundled `Result` holds with the concrete data. -/
def result_holds : Result where
  data := witnessData
  model₁ := fastModel
  model₂ := slowModel
  bridge₁ := bridge_fast
  bridge₂ := bridge_slow
  same_coupling := rfl
  distinguishable := survival_ne
  no_function_of_coupling := no_function_of_coupling

/-- The main claim. -/
theorem mainClaim : MainClaim := ⟨result_holds⟩

end ChemRelation
