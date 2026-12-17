/-
  Proofs for the conditional composition between TH-000238 (Preformed Dimer
  Mass-Action Population Model) and TH-000239 (Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission).

  The proofs supply the left equilibrium value of the right theory's constant
  ground-state monomer concentration, instantiate the right dynamic-excimer
  theorem with the effective formation rate `k_f [M]`, and derive the strict
  increase of the initial excimer formation slope with the left total
  concentration `C`.
-/
import Definitions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChemRelation

open DIMEREQ EXCIMERKIN

noncomputable section

/-- The composed ground-state monomer concentration is definitionally the left
equilibrium monomer concentration. -/
theorem groundStateMonomer_eq (K C : ℝ) :
    groundStateMonomer K C = DIMEREQ.monomerConc K C := rfl

/-- The composed formation rate is definitionally `k_f` times the left
equilibrium monomer concentration. -/
theorem composedFormationRate_eq (kf K C : ℝ) :
    composedFormationRate kf K C = kf * DIMEREQ.monomerConc K C := rfl

/-- The composed formation rate is the right formation rate evaluated at the
left equilibrium monomer concentration. -/
theorem composedFormationRate_eq_rightFormationRate (kf K C : ℝ) :
    composedFormationRate kf K C =
      rightFormationRate kf (groundStateMonomer K C) := rfl

/-- Under the bridge identification of `M` with `monomerConc K C`, the composed
formation rate is the right formation rate `k_f M`. -/
theorem composedFormationRate_eq_rightFormationRate_of_bridge
    (kf K C M : ℝ) (hM : M = DIMEREQ.monomerConc K C) :
    composedFormationRate kf K C = rightFormationRate kf M := by
  unfold composedFormationRate groundStateMonomer rightFormationRate
  rw [hM]

/-- The composed initial slope is definitionally `N_0` times the composed
formation rate. -/
theorem composedInitialSlope_eq_rightInitialSlope (N0 kf K C M : ℝ)
    (hM : M = DIMEREQ.monomerConc K C) :
    composedInitialSlope N0 kf K C = rightInitialSlope N0 kf M := by
  unfold composedInitialSlope composedFormationRate groundStateMonomer
    rightInitialSlope rightFormationRate
  rw [hM]

/-- For `K > 0`, the left equilibrium monomer concentration is strictly
increasing in the total concentration `C` on the positive domain. -/
theorem monomerConc_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (fun C => DIMEREQ.monomerConc K C) (Set.Ioi 0) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  have harg₁ : 0 ≤ 1 + 8 * K * C₁ := by
    have hKC : 0 < K * C₁ := mul_pos hK hC₁
    nlinarith
  have harg : 1 + 8 * K * C₁ < 1 + 8 * K * C₂ := by
    have hKCdiff : 0 < K * (C₂ - C₁) := mul_pos hK (by linarith)
    nlinarith
  have hs : Real.sqrt (1 + 8 * K * C₁) < Real.sqrt (1 + 8 * K * C₂) :=
    Real.sqrt_lt_sqrt harg₁ harg
  have hden : 0 < 4 * K := by positivity
  unfold DIMEREQ.monomerConc DIMEREQ.discriminantSqrt
  exact div_lt_div_of_pos_right (by linarith) hden

/-- For `K > 0` and `0 < C₁ < C₂`, the left equilibrium monomer concentration
strictly increases from `C₁` to `C₂`. -/
theorem monomerConc_lt_of_lt {K C₁ C₂ : ℝ} (hK : 0 < K) (hC₁ : 0 < C₁)
    (hlt : C₁ < C₂) :
    DIMEREQ.monomerConc K C₁ < DIMEREQ.monomerConc K C₂ :=
  monomerConc_strictMonoOn hK hC₁ (lt_trans hC₁ hlt) hlt

/-- Under the bridge, the right effective formation rate `k_f M` is strictly
positive. -/
theorem composedFormationRate_pos {kf K C : ℝ} (hkf : 0 < kf) (hK : 0 < K)
    (hC : 0 < C) :
    0 < composedFormationRate kf K C := by
  unfold composedFormationRate groundStateMonomer
  exact mul_pos hkf (DIMEREQ.monomerConc_pos hK hC)

/-- Under the bridge, the composed initial excimer formation slope is strictly
positive. -/
theorem composedInitialSlope_pos {N0 kf K C : ℝ} (hN0 : 0 < N0) (hkf : 0 < kf)
    (hK : 0 < K) (hC : 0 < C) :
    0 < composedInitialSlope N0 kf K C := by
  unfold composedInitialSlope
  exact mul_pos hN0 (composedFormationRate_pos hkf hK hC)

/-- The composed initial excimer formation slope is the derivative at `t = 0`
of the right nondegenerate excimer population at the bridged formation rate. -/
theorem composedInitialSlope_eq_deriv (N0 kM kf K C kD : ℝ)
    (hne : EXCIMERKIN.gamma kM (composedFormationRate kf K C) ≠ kD) :
    deriv
        (EXCIMERKIN.excimerPopulationNondeg N0 kM
          (composedFormationRate kf K C) kD) 0 =
      composedInitialSlope N0 kf K C := by
  have hder := EXCIMERKIN.hasDerivAt_excimerPopulationNondeg_zero N0 kM
    (composedFormationRate kf K C) kD hne
  rw [hder.deriv]
  rfl

/-- Under the bridge, the initial excimer formation slope strictly increases
with the left total concentration `C`. -/
theorem composedInitialSlope_lt_of_lt {N0 kf K C₁ C₂ : ℝ} (hN0 : 0 < N0)
    (hkf : 0 < kf) (hK : 0 < K) (hC₁ : 0 < C₁) (hlt : C₁ < C₂) :
    composedInitialSlope N0 kf K C₁ < composedInitialSlope N0 kf K C₂ := by
  have hm : DIMEREQ.monomerConc K C₁ < DIMEREQ.monomerConc K C₂ :=
    monomerConc_lt_of_lt hK hC₁ hlt
  have hmul : kf * DIMEREQ.monomerConc K C₁ <
      kf * DIMEREQ.monomerConc K C₂ :=
    mul_lt_mul_of_pos_left hm hkf
  unfold composedInitialSlope composedFormationRate groundStateMonomer
  exact mul_lt_mul_of_pos_left hmul hN0

/-- The conditional composition theorem.  Under the bridge premise and the
positivity hypotheses, the left model supplies the right theory's constant
ground-state monomer concentration, the left positive-equilibrium
characterization holds at that value, the right dynamic-excimer theorem holds
at the effective formation rate `k_f M`, the initial excimer slope equals
`N_0 k_f M` and is positive, and that slope strictly increases with `C`. -/
theorem result (K C kf M N0 kM kD : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hkf : 0 < kf)
    (hM : M = DIMEREQ.monomerConc K C)
    (hN0 : 0 < N0) (hkM : 0 < kM) (hkD : 0 < kD) :
    RelationStatement K C kf M N0 kM kD := by
  have hMpos : 0 < M := by
    rw [hM]
    exact DIMEREQ.monomerConc_pos hK hC
  have hkfMpos : 0 < kf * M := mul_pos hkf hMpos
  have hEq : DIMEREQ.IsPositiveEquilibrium K C M (DIMEREQ.dimerConc K C) := by
    rw [hM]
    exact DIMEREQ.positive_equilibrium_exists hK hC
  have hUniq : ∀ m d : ℝ, DIMEREQ.IsPositiveEquilibrium K C m d →
      m = M ∧ d = DIMEREQ.dimerConc K C := by
    intro m d hpd
    have h := DIMEREQ.unique_positive_equilibrium hK hC hpd
    exact ⟨h.1.trans hM.symm, h.2⟩
  have hSlopeEq : composedInitialSlope N0 kf K C = N0 * (kf * M) := by
    unfold composedInitialSlope composedFormationRate groundStateMonomer
    rw [hM]
  have hDyn := EXCIMERKIN.dynamic_excimer_kinetics N0 kM (kf * M) kD
    hN0 hkM hkfMpos hkD
  refine ⟨⟨hK, hC, hkf, hM⟩, hEq, hUniq, hMpos, hkfMpos,
    composedInitialSlope_pos hN0 hkf hK hC, hSlopeEq, hDyn.1, hDyn.2, ?_, ?_⟩
  · intro hne
    exact EXCIMERKIN.excimer_delayed_onset_nondegenerate N0 kM (kf * M) kD hne
  · intro C₁ C₂ hC₁ hlt
    exact composedInitialSlope_lt_of_lt hN0 hkf hK hC₁ hlt

end

end ChemRelation
