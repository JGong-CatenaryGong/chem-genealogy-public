/-
  Theory TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  (反应焓与反应熵的 Kirchhoff 温度定律)
  Proofs.Examples: concrete models and non-triviality checks.

  The Theory Card does not specify numerical thermochemical data.  These
  examples only witness that the formal structures are inhabited by
  non-degenerate models and that the reported laws are not vacuous:

  * `linearModel`: a two-species reaction with stoichiometric coefficients
    $\nu_A=-1$, $\nu_B=+1$, heat capacities $C_{p,A}^\circ(T)=1$ and
    $C_{p,B}^\circ(T)=3+2T$, so $\Delta_rC_p^\circ(T)=2+2T$ is genuinely
    temperature dependent.  Its reaction enthalpy and entropy are
    $\Delta_rH^\circ(T)=2T+T^2$ and $\Delta_rS^\circ(T)=2\ln T+2T$.
  * `phaseModel`: a one-species reaction with a phase transition at
    $T_{\mathrm{tr}}=1$, low/high heat capacities $1$ and $2$, enthalpy
    branches $T$ and $2T$, entropy branches $\ln T$ and $2\ln T+3$.  The
    explicit transition enthalpy and entropy are $1$ and $3$.

  All examples are checked against the main theorems; no extra assumption or
  undecided proposition is used.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements

namespace Kirchhoff
namespace Examples

open Filter
open scoped BigOperators Topology
open Set

/-! ### A two-species smooth model with temperature-dependent heat capacity -/

/-- Stoichiometric coefficients of a two-species reaction: `-1` and `+1`. -/
def nuTwo : Fin 2 → ℝ := ![-1, 1]

/-- Standard molar heat capacities: the first species is constant `1`, the
second is `3 + 2T`. -/
def cpTwo : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun T => 3 + 2 * T]

/-- The reaction heat capacity of the two-species example is
$$\Delta_rC_p^\circ(T)=2+2T,$$
which is not constant. -/
lemma reactionHeatCapacity_two (T : ℝ) :
    reactionHeatCapacity nuTwo cpTwo T = 2 + 2 * T := by
  simp [reactionHeatCapacity, nuTwo, cpTwo, Fin.sum_univ_two]
  ring

/-- The reaction enthalpy $2T+T^2$ has derivative $2+2T$. -/
lemma hasDerivAt_linearH (T : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t + t ^ 2) (2 + 2 * T) T := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 T := by
    simpa using (hasDerivAt_id T).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * T) T := by
    simpa using (hasDerivAt_id T).pow 2
  have h := h1.add h2
  simpa using h

/-- The reaction entropy $2\ln T+2T$ has derivative $(2+2T)/T$ for $T>0$. -/
lemma hasDerivAt_linearS (T : ℝ) (hT : 0 < T) :
    HasDerivAt (fun t : ℝ => 2 * Real.log t + 2 * t) ((2 + 2 * T) / T) T := by
  have hlog : HasDerivAt (fun t : ℝ => Real.log t) T⁻¹ T :=
    Real.hasDerivAt_log (ne_of_gt hT)
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * T⁻¹) T := by
    simpa using hlog.const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 T := by
    simpa using (hasDerivAt_id T).const_mul 2
  have h := h1.add h2
  convert h using 1
  field_simp

/-- A smooth Kirchhoff model with a genuinely temperature-dependent reaction
heat capacity $\Delta_rC_p^\circ(T)=2+2T$. -/
noncomputable def linearModel : KirchhoffSystem (Fin 2) where
  ν := nuTwo
  Cp := cpTwo
  H := fun t => 2 * t + t ^ 2
  S := fun t => 2 * Real.log t + 2 * t
  enthalpy_deriv := by
    intro T _
    rw [reactionHeatCapacity_two]
    exact hasDerivAt_linearH T
  entropy_deriv := by
    intro T hT
    rw [reactionHeatCapacity_two]
    exact hasDerivAt_linearS T hT
  deltaCp_continuous := by
    have h : reactionHeatCapacity nuTwo cpTwo = fun T : ℝ => 2 + 2 * T := by
      funext T
      exact reactionHeatCapacity_two T
    rw [h]
    continuity

/-- Reaction heat capacity of `linearModel` in terms of `linearModel`'s own
fields (the definitional unfolding of the finite sum). -/
lemma linearModel_deltaCp (T : ℝ) :
    reactionHeatCapacity linearModel.ν linearModel.Cp T = 2 + 2 * T :=
  reactionHeatCapacity_two T

/-- The smooth model class is inhabited. -/
theorem smooth_model_inhabited : Nonempty (KirchhoffSystem (Fin 2)) :=
  ⟨linearModel⟩

/-- The two-species model is non-degenerate: its reaction heat capacity at
$T=1$ is $4$, while at $T=0$ it is $2$; in particular it is not constant. -/
theorem reactionHeatCapacity_two_nondegenerate :
    reactionHeatCapacity nuTwo cpTwo 1 ≠ reactionHeatCapacity nuTwo cpTwo 0 := by
  rw [reactionHeatCapacity_two, reactionHeatCapacity_two]
  norm_num

/-- Check of the derivative form at $T=1$: the enthalpy derivative is
$\Delta_rC_p^\circ(1)=4$. -/
theorem linearModel_enthalpy_deriv_check :
    HasDerivAt linearModel.H (4 : ℝ) 1 := by
  have h := enthalpy_hasDerivAt linearModel (T := 1) one_pos
  rw [linearModel_deltaCp] at h
  norm_num at h ⊢
  exact h

/-- Check of the derivative form at $T=1$: the entropy derivative is
$\Delta_rC_p^\circ(1)/1=4$. -/
theorem linearModel_entropy_deriv_check :
    HasDerivAt linearModel.S (4 : ℝ) 1 := by
  have h := entropy_hasDerivAt linearModel (T := 1) one_pos
  rw [linearModel_deltaCp] at h
  norm_num at h ⊢
  exact h

/-- The integral of the variable heat capacity $2+2T$ over $[1,2]$ is $5$. -/
lemma integral_two_add_two_mul :
    ∫ T in (1 : ℝ)..2, (2 + 2 * T) = 5 := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun y : ℝ => 2 * y + y ^ 2) (2 + 2 * x) x := by
    intro x _
    exact hasDerivAt_linearH x
  have hint : IntervalIntegrable (fun x : ℝ => 2 + 2 * x)
      MeasureTheory.volume 1 2 :=
    (by continuity : Continuous (fun x : ℝ => 2 + 2 * x)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hval : (fun y : ℝ => 2 * y + y ^ 2) 2 -
      (fun y : ℝ => 2 * y + y ^ 2) 1 = 5 := by norm_num
  rw [hval] at h
  exact h

/-- Check of the integrated enthalpy law for the two-species model on
$[1,2]$: $\Delta_rH^\circ(2)=\Delta_rH^\circ(1)+5$. -/
theorem linearModel_enthalpy_integral_check :
    linearModel.H 2 = linearModel.H 1 + 5 := by
  have h := enthalpy_integral linearModel (T1 := 1) (T2 := 2)
    one_pos (by norm_num)
  simp only [linearModel_deltaCp] at h
  rw [integral_two_add_two_mul] at h
  exact h

/-- The integral of $\Delta_rC_p^\circ(T)/T=(2+2T)/T$ over $[1,2]$ is
$2\ln 2+2$. -/
lemma integral_entropy_two :
    ∫ T in (1 : ℝ)..2, (2 + 2 * T) / T = 2 * Real.log 2 + 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun y : ℝ => 2 * Real.log y + 2 * y) ((2 + 2 * x) / x) x := by
    intro x hx
    rw [Set.uIcc] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    exact hasDerivAt_linearS x hxpos
  have hint : IntervalIntegrable (fun x : ℝ => (2 + 2 * x) / x)
      MeasureTheory.volume 1 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id ?_
    intro x hx
    rw [Set.uIcc] at hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hval : (fun y : ℝ => 2 * Real.log y + 2 * y) 2 -
      (fun y : ℝ => 2 * Real.log y + 2 * y) 1 = 2 * Real.log 2 + 2 := by
    simp only [Real.log_one, mul_zero, zero_add]
    ring
  rw [hval] at h
  exact h

/-- Check of the integrated entropy law for the two-species model on
$[1,2]$: $\Delta_rS^\circ(2)=\Delta_rS^\circ(1)+2\ln 2+2$. -/
theorem linearModel_entropy_integral_check :
    linearModel.S 2 = linearModel.S 1 + (2 * Real.log 2 + 2) := by
  have h := entropy_integral linearModel (T1 := 1) (T2 := 2)
    one_pos (by norm_num)
  simp only [linearModel_deltaCp] at h
  rw [integral_entropy_two] at h
  exact h

/-! ### A phase-transition model -/

/-- One species with stoichiometric coefficient $+1$. -/
def nuOne : Fin 1 → ℝ := ![1]

/-- Low-temperature standard heat capacity: constant $1$. -/
def cpLowOne : Fin 1 → ℝ → ℝ := ![fun _ => 1]

/-- High-temperature standard heat capacity: constant $2$. -/
def cpHighOne : Fin 1 → ℝ → ℝ := ![fun _ => 2]

lemma reactionHeatCapacity_one_low (T : ℝ) :
    reactionHeatCapacity nuOne cpLowOne T = 1 := by
  simp [reactionHeatCapacity, nuOne, cpLowOne, Fin.sum_univ_one]

lemma reactionHeatCapacity_one_high (T : ℝ) :
    reactionHeatCapacity nuOne cpHighOne T = 2 := by
  simp [reactionHeatCapacity, nuOne, cpHighOne, Fin.sum_univ_one]

/-- A phase-transition model at $T_{\mathrm{tr}}=1$: enthalpy branches
$T$ and $2T$ (transition enthalpy $1$), entropy branches $\ln T$ and
$2\ln T+3$ (transition entropy $3$), heat capacities $1$ and $2$. -/
noncomputable def phaseModel : PhaseTransitionSystem (Fin 1) where
  Tt := 1
  Tt_pos := one_pos
  ν := nuOne
  CpLow := cpLowOne
  CpHigh := cpHighOne
  Hlow := fun T => T
  Hhigh := fun T => 2 * T
  Slow := fun T => Real.log T
  Shigh := fun T => 2 * Real.log T + 3
  Hlow_tendsto := by
    have h : Tendsto (fun T : ℝ => T) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h
  Hhigh_tendsto := by
    have h : Tendsto (fun T : ℝ => T) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul (2 : ℝ)
  Slow_tendsto := by
    have h : Tendsto (fun T : ℝ => Real.log T) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h
  Shigh_tendsto := by
    have hlog : Tendsto (fun T : ℝ => Real.log T) (𝓝[>] (1 : ℝ))
        (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h := (hlog.const_mul (2 : ℝ)).add_const 3
    show Tendsto (fun T : ℝ => 2 * Real.log T + 3) (𝓝[>] (1 : ℝ))
      (𝓝 (2 * Real.log 1 + 3))
    simpa using h
  cpLow_continuous := by
    have h : reactionHeatCapacity nuOne cpLowOne = fun _ => (1 : ℝ) := by
      funext T
      exact reactionHeatCapacity_one_low T
    rw [h]
    exact continuous_const
  cpHigh_continuous := by
    have h : reactionHeatCapacity nuOne cpHighOne = fun _ => (2 : ℝ) := by
      funext T
      exact reactionHeatCapacity_one_high T
    rw [h]
    exact continuous_const
  enthalpy_deriv_low := by
    intro T _ _
    rw [reactionHeatCapacity_one_low]
    simpa using (hasDerivAt_id T)
  enthalpy_deriv_high := by
    intro T _
    rw [reactionHeatCapacity_one_high]
    simpa using (hasDerivAt_id T).const_mul (2 : ℝ)
  entropy_deriv_low := by
    intro T hT _
    rw [reactionHeatCapacity_one_low]
    simpa using Real.hasDerivAt_log (ne_of_gt hT)
  entropy_deriv_high := by
    intro T hTt
    rw [reactionHeatCapacity_one_high]
    have hTpos : 0 < T := lt_trans zero_lt_one hTt
    have hlog : HasDerivAt (fun t : ℝ => Real.log t) T⁻¹ T :=
      Real.hasDerivAt_log (ne_of_gt hTpos)
    have h := (hlog.const_mul (2 : ℝ)).add_const 3
    simpa [div_eq_mul_inv] using h

/-- The phase-transition model class is inhabited. -/
theorem phase_model_inhabited : Nonempty (PhaseTransitionSystem (Fin 1)) :=
  ⟨phaseModel⟩

/-- The transition enthalpy of the example is
$H_{\mathrm{high}}(1)-H_{\mathrm{low}}(1)=2-1=1$. -/
theorem phaseModel_transitionEnthalpy : phaseModel.transitionEnthalpy = 1 := by
  norm_num [PhaseTransitionSystem.transitionEnthalpy, phaseModel]

/-- The transition entropy of the example is
$S_{\mathrm{high}}(1)-S_{\mathrm{low}}(1)=3-0=3$. -/
theorem phaseModel_transitionEntropy : phaseModel.transitionEntropy = 3 := by
  norm_num [PhaseTransitionSystem.transitionEntropy, phaseModel]

lemma phase_cpLow_integral :
    ∫ T in (1 / 2 : ℝ)..1, reactionHeatCapacity nuOne cpLowOne T = 1 / 2 := by
  have hfun : reactionHeatCapacity nuOne cpLowOne = fun _ => (1 : ℝ) := by
    funext T
    exact reactionHeatCapacity_one_low T
  rw [hfun]
  simp only [Pi.one_apply]
  norm_num

lemma phase_cpHigh_integral :
    ∫ T in (1 : ℝ)..2, reactionHeatCapacity nuOne cpHighOne T = 2 := by
  have hfun : reactionHeatCapacity nuOne cpHighOne = fun _ => (2 : ℝ) := by
    funext T
    exact reactionHeatCapacity_one_high T
  rw [hfun]
  simp only [Pi.one_apply]
  norm_num

lemma phase_entropy_low_integral :
    ∫ T in (1 / 2 : ℝ)..1, reactionHeatCapacity nuOne cpLowOne T / T
      = Real.log 2 := by
  have hfun : reactionHeatCapacity nuOne cpLowOne = fun _ => (1 : ℝ) := by
    funext T
    exact reactionHeatCapacity_one_low T
  rw [hfun]
  simp only [Pi.one_apply]
  have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x := by
    intro x hx
    rw [Set.uIcc] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    simpa using Real.hasDerivAt_log (ne_of_gt hxpos)
  have hint : IntervalIntegrable (fun x : ℝ => 1 / x)
      MeasureTheory.volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine continuous_const.continuousOn.div continuousOn_id ?_
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hval : Real.log (1 : ℝ) - Real.log (1 / 2) = Real.log 2 := by
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one]
    ring
  change ∫ x in (1 / 2 : ℝ)..1, 1 / x = Real.log 1 - Real.log (1 / 2) at h
  rw [hval] at h
  exact h

lemma phase_entropy_high_integral :
    ∫ T in (1 : ℝ)..2, reactionHeatCapacity nuOne cpHighOne T / T
      = 2 * Real.log 2 := by
  have hfun : reactionHeatCapacity nuOne cpHighOne = fun _ => (2 : ℝ) := by
    funext T
    exact reactionHeatCapacity_one_high T
  rw [hfun]
  simp only [Pi.one_apply]
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 / x) x := by
    intro x hx
    rw [Set.uIcc] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hlog : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x :=
      Real.hasDerivAt_log (ne_of_gt hxpos)
    have h := hlog.const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using h
  have hint : IntervalIntegrable (fun x : ℝ => 2 / x)
      MeasureTheory.volume 1 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine continuous_const.continuousOn.div continuousOn_id ?_
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hval : (fun y : ℝ => 2 * Real.log y) 2 -
      (fun y : ℝ => 2 * Real.log y) 1 = 2 * Real.log 2 := by
    simp only [Real.log_one, mul_zero]
    ring
  rw [hval] at h
  exact h

/-- Check of the phase-transition enthalpy formula on $[1/2,2]$ with
$T_{\mathrm{tr}}=1$:
$H_{\mathrm{high}}(2)-H_{\mathrm{low}}(1/2)=1/2+1+2=7/2$. -/
theorem phaseModel_enthalpy_integral_check :
    phaseModel.Hhigh 2 - phaseModel.Hlow (1 / 2) = 7 / 2 := by
  have h := phaseTransition_enthalpy phaseModel (T1 := 1 / 2) (T2 := 2)
    (by norm_num) (by norm_num [phaseModel]) (by norm_num [phaseModel])
  rw [phaseModel_transitionEnthalpy] at h
  simp only [phaseModel] at h
  rw [phase_cpLow_integral, phase_cpHigh_integral] at h
  simp only [phaseModel] at h ⊢
  norm_num at h ⊢

/-- Check of the phase-transition entropy formula on $[1/2,2]$ with
$T_{\mathrm{tr}}=1$:
$S_{\mathrm{high}}(2)-S_{\mathrm{low}}(1/2)=\ln 2+3+2\ln 2=3\ln 2+3$. -/
theorem phaseModel_entropy_integral_check :
    phaseModel.Shigh 2 - phaseModel.Slow (1 / 2) = 3 * Real.log 2 + 3 := by
  have h := phaseTransition_entropy phaseModel (T1 := 1 / 2) (T2 := 2)
    (by norm_num) (by norm_num [phaseModel]) (by norm_num [phaseModel])
  rw [phaseModel_transitionEntropy] at h
  simp only [phaseModel] at h
  rw [phase_entropy_low_integral, phase_entropy_high_integral] at h
  have hlog : Real.log (1 / 2) = - Real.log 2 := by
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one]
    ring
  simp only [phaseModel, hlog] at h ⊢
  linarith

/-- The transition entropy of the example is nonzero, so the explicit
transition term is not vacuous. -/
theorem phaseModel_entropy_change_ne_zero :
    phaseModel.Shigh 2 - phaseModel.Slow (1 / 2) ≠ 0 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := phaseModel_entropy_integral_check
  linarith

/-- The physical enthalpy of the phase-transition model is not
differentiable at the transition temperature: the explicit transition term
cannot be replaced by one globally smooth heat-capacity function. -/
theorem phaseModel_enthalpy_not_differentiable :
    ¬ DifferentiableAt ℝ phaseModel.enthalpy 1 := by
  have hjump : phaseModel.Hlow phaseModel.Tt ≠ phaseModel.Hhigh phaseModel.Tt := by
    norm_num [phaseModel]
  simpa [phaseModel] using
    phaseTransition_enthalpy_not_differentiable phaseModel hjump

end Examples
end Kirchhoff
