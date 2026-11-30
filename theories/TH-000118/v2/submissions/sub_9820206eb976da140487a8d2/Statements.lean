/-
  Theory TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  (反应焓与反应熵的 Kirchhoff 温度定律)
  Statements module: the reported derivative and integrated laws, the
  phase-transition clause, and the non-differentiability that forces explicit
  transition terms.

  Reported statement (Theory Card v2, statement_en):
  For a reaction at fixed pressure and fixed standard-state convention,
  $\Delta_rC_p^\circ=\sum_i\nu_iC_{p,i}^\circ$, and for $T>0$
  $(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ$,
  $(\partial\Delta_rS^\circ/\partial T)_p=\Delta_rC_p^\circ/T$.  Consequently
  $\Delta_rH^\circ(T_2)=\Delta_rH^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ\,dT$
  and
  $\Delta_rS^\circ(T_2)=\Delta_rS^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ/T\,dT$.
  Across a phase transition the transition enthalpy/entropy must be added
  explicitly.

  Formalization discipline: the two derivative laws are the explicit fields
  of `KirchhoffSystem`; the integrated laws are *proved* from them by the
  fundamental theorem of calculus.  No thermodynamic bridge premise is
  invented.  See report.json (premise_gaps).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions

namespace Kirchhoff

open Filter
open scoped BigOperators Topology
open Set

/-! ### Derivative forms of Kirchhoff's laws -/

/-- **Kirchhoff enthalpy law (derivative form).** For a smooth standard-state
model, at every temperature $T>0$,
$$(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ(T)
=\sum_i\nu_iC_{p,i}^\circ(T).$$
This is the first reported constitutive law, restated from the explicit
model field. -/
theorem enthalpy_hasDerivAt {ι : Type*} [Fintype ι] (M : KirchhoffSystem ι)
    {T : ℝ} (hT : 0 < T) :
    HasDerivAt M.H (reactionHeatCapacity M.ν M.Cp T) T :=
  M.enthalpy_deriv T hT

/-- **Kirchhoff entropy law (derivative form).** For a smooth standard-state
model, at every temperature $T>0$,
$$(\partial\Delta_rS^\circ/\partial T)_p
=\Delta_rC_p^\circ(T)/T=\sum_i\nu_iC_{p,i}^\circ(T)/T.$$
This is the second reported constitutive law, restated from the explicit
model field. -/
theorem entropy_hasDerivAt {ι : Type*} [Fintype ι] (M : KirchhoffSystem ι)
    {T : ℝ} (hT : 0 < T) :
    HasDerivAt M.S (reactionHeatCapacity M.ν M.Cp T / T) T :=
  M.entropy_deriv T hT

/-! ### Integrated forms for a smooth standard-state model -/

/-- **Integrated Kirchhoff enthalpy law.** For positive temperatures
$T_1,T_2>0$, the standard reaction enthalpy satisfies
$$\Delta_rH^\circ(T_2)
=\Delta_rH^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)\,dT.$$
This is proved by the fundamental theorem of calculus from the enthalpy
derivative field; it does not assume that $\Delta_rH^\circ$ or
$\Delta_rC_p^\circ$ is constant. -/
theorem enthalpy_integral {ι : Type*} [Fintype ι] (M : KirchhoffSystem ι)
    {T1 T2 : ℝ} (h1 : 0 < T1) (h2 : 0 < T2) :
    M.H T2 = M.H T1 + ∫ T in T1..T2, reactionHeatCapacity M.ν M.Cp T := by
  have hderiv : ∀ T ∈ Set.uIcc T1 T2,
      HasDerivAt M.H (reactionHeatCapacity M.ν M.Cp T) T := by
    intro T hT
    rw [Set.uIcc] at hT
    exact M.enthalpy_deriv T (lt_of_lt_of_le (lt_min h1 h2) hT.1)
  have hint : IntervalIntegrable (reactionHeatCapacity M.ν M.Cp)
      MeasureTheory.volume T1 T2 :=
    M.deltaCp_continuous.intervalIntegrable T1 T2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

/-- **Integrated Kirchhoff entropy law.** For positive temperatures
$T_1,T_2>0$, the standard reaction entropy satisfies
$$\Delta_rS^\circ(T_2)
=\Delta_rS^\circ(T_1)+\int_{T_1}^{T_2}\frac{\Delta_rC_p^\circ(T)}{T}\,dT.$$
This is proved by the fundamental theorem of calculus from the entropy
derivative field; it does not assume that $\Delta_rS^\circ$ or
$\Delta_rC_p^\circ$ is constant.  The positivity of the temperatures makes
the integrand continuous on the interval. -/
theorem entropy_integral {ι : Type*} [Fintype ι] (M : KirchhoffSystem ι)
    {T1 T2 : ℝ} (h1 : 0 < T1) (h2 : 0 < T2) :
    M.S T2 = M.S T1 + ∫ T in T1..T2, reactionHeatCapacity M.ν M.Cp T / T := by
  have hderiv : ∀ T ∈ Set.uIcc T1 T2,
      HasDerivAt M.S (reactionHeatCapacity M.ν M.Cp T / T) T := by
    intro T hT
    rw [Set.uIcc] at hT
    exact M.entropy_deriv T (lt_of_lt_of_le (lt_min h1 h2) hT.1)
  have hint : IntervalIntegrable
      (fun T : ℝ => reactionHeatCapacity M.ν M.Cp T / T)
      MeasureTheory.volume T1 T2 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine M.deltaCp_continuous.continuousOn.div continuousOn_id ?_
    intro x hx
    rw [Set.uIcc] at hx
    exact ne_of_gt (lt_of_lt_of_le (lt_min h1 h2) hx.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

/-- Both integrated Kirchhoff laws as a single conjunction, matching the two
displayed formulas of the Theory Card. -/
theorem integrated_laws {ι : Type*} [Fintype ι] (M : KirchhoffSystem ι)
    {T1 T2 : ℝ} (h1 : 0 < T1) (h2 : 0 < T2) :
    (M.H T2 = M.H T1 + ∫ T in T1..T2, reactionHeatCapacity M.ν M.Cp T) ∧
      (M.S T2 =
        M.S T1 + ∫ T in T1..T2, reactionHeatCapacity M.ν M.Cp T / T) :=
  ⟨enthalpy_integral M h1 h2, entropy_integral M h1 h2⟩

/-! ### Phase transition clause -/

/-- **Integrated Kirchhoff enthalpy law across a phase transition.**  Suppose
`T1 < Tt < T2` and the reaction has a phase transition at `Tt > 0`, with
smooth enthalpy branches below and above `Tt`.  Then
$$\Delta_rH^\circ(T_2)-\Delta_rH^\circ(T_1)
=\int_{T_1}^{T_{\mathrm{tr}}}\Delta_rC_{p,\mathrm{low}}^\circ\,dT
+\Delta_{\mathrm{tr}}H
+\int_{T_{\mathrm{tr}}}^{T_2}\Delta_rC_{p,\mathrm{high}}^\circ\,dT,$$
where $\Delta_{\mathrm{tr}}H=H_{\mathrm{high}}(T_{\mathrm{tr}})-H_{\mathrm{low}}(T_{\mathrm{tr}})$
is the explicit transition enthalpy.  The two branches are integrated
separately; no single smooth heat-capacity function is used across `Tt`. -/
theorem phaseTransition_enthalpy {ι : Type*} [Fintype ι]
    (P : PhaseTransitionSystem ι) {T1 T2 : ℝ}
    (h1 : 0 < T1) (h1t : T1 < P.Tt) (ht2 : P.Tt < T2) :
    P.Hhigh T2 - P.Hlow T1 =
      (∫ T in T1..P.Tt, reactionHeatCapacity P.ν P.CpLow T)
        + P.transitionEnthalpy
        + (∫ T in P.Tt..T2, reactionHeatCapacity P.ν P.CpHigh T) := by
  have hlow : (∫ T in T1..P.Tt, reactionHeatCapacity P.ν P.CpLow T)
      = P.Hlow P.Tt - P.Hlow T1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := P.Hlow) (f' := reactionHeatCapacity P.ν P.CpLow) h1t ?_ ?_ ?_ ?_
    · intro x hx
      exact P.enthalpy_deriv_low x (lt_of_lt_of_le h1 hx.1.le) hx.2
    · exact P.cpLow_continuous.intervalIntegrable _ _
    · exact (P.enthalpy_deriv_low T1 h1 h1t).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · exact P.Hlow_tendsto
  have hhigh : (∫ T in P.Tt..T2, reactionHeatCapacity P.ν P.CpHigh T)
      = P.Hhigh T2 - P.Hhigh P.Tt := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := P.Hhigh) (f' := reactionHeatCapacity P.ν P.CpHigh) ht2 ?_ ?_ ?_ ?_
    · intro x hx
      exact P.enthalpy_deriv_high x hx.1
    · exact P.cpHigh_continuous.intervalIntegrable _ _
    · exact P.Hhigh_tendsto
    · exact (P.enthalpy_deriv_high T2 ht2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  rw [hlow, hhigh]
  unfold PhaseTransitionSystem.transitionEnthalpy
  ring

/-- **Integrated Kirchhoff entropy law across a phase transition.**  With the
same branch data and `T1 < Tt < T2`,
$$\Delta_rS^\circ(T_2)-\Delta_rS^\circ(T_1)
=\int_{T_1}^{T_{\mathrm{tr}}}\frac{\Delta_rC_{p,\mathrm{low}}^\circ}{T}\,dT
+\Delta_{\mathrm{tr}}S
+\int_{T_{\mathrm{tr}}}^{T_2}\frac{\Delta_rC_{p,\mathrm{high}}^\circ}{T}\,dT,$$
where $\Delta_{\mathrm{tr}}S=S_{\mathrm{high}}(T_{\mathrm{tr}})-S_{\mathrm{low}}(T_{\mathrm{tr}})$
is the explicit transition entropy.  The transition entropy is kept as
explicit data; no relation such as $\Delta_{\mathrm{tr}}S=\Delta_{\mathrm{tr}}H/T_{\mathrm{tr}}$
is assumed, since the Theory Card does not state one. -/
theorem phaseTransition_entropy {ι : Type*} [Fintype ι]
    (P : PhaseTransitionSystem ι) {T1 T2 : ℝ}
    (h1 : 0 < T1) (h1t : T1 < P.Tt) (ht2 : P.Tt < T2) :
    P.Shigh T2 - P.Slow T1 =
      (∫ T in T1..P.Tt, reactionHeatCapacity P.ν P.CpLow T / T)
        + P.transitionEntropy
        + (∫ T in P.Tt..T2, reactionHeatCapacity P.ν P.CpHigh T / T) := by
  have hlow : (∫ T in T1..P.Tt, reactionHeatCapacity P.ν P.CpLow T / T)
      = P.Slow P.Tt - P.Slow T1 := by
    have hint : IntervalIntegrable
        (fun T : ℝ => reactionHeatCapacity P.ν P.CpLow T / T)
        MeasureTheory.volume T1 P.Tt := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le h1t.le]
      refine P.cpLow_continuous.continuousOn.div continuousOn_id ?_
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le h1 hx.1)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := P.Slow) (f' := fun T : ℝ => reactionHeatCapacity P.ν P.CpLow T / T)
      h1t ?_ hint ?_ ?_
    · intro x hx
      exact P.entropy_deriv_low x (lt_of_lt_of_le h1 hx.1.le) hx.2
    · exact (P.entropy_deriv_low T1 h1 h1t).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · exact P.Slow_tendsto
  have hhigh : (∫ T in P.Tt..T2, reactionHeatCapacity P.ν P.CpHigh T / T)
      = P.Shigh T2 - P.Shigh P.Tt := by
    have hint : IntervalIntegrable
        (fun T : ℝ => reactionHeatCapacity P.ν P.CpHigh T / T)
        MeasureTheory.volume P.Tt T2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht2.le]
      refine P.cpHigh_continuous.continuousOn.div continuousOn_id ?_
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le P.Tt_pos hx.1)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := P.Shigh) (f' := fun T : ℝ => reactionHeatCapacity P.ν P.CpHigh T / T)
      ht2 ?_ hint ?_ ?_
    · intro x hx
      exact P.entropy_deriv_high x hx.1
    · exact P.Shigh_tendsto
    · exact (P.entropy_deriv_high T2 ht2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  rw [hlow, hhigh]
  unfold PhaseTransitionSystem.transitionEntropy
  ring

/-- **A globally smooth heat-capacity function cannot cross the transition.**
If the two enthalpy branches have different values at the transition
temperature, then the piecewise physical enthalpy `P.enthalpy` is not
differentiable at `Tt`.  Hence the transition enthalpy cannot be absorbed
into one globally smooth heat-capacity function: the branch split and the
explicit transition term are necessary, as required by the Theory Card. -/
theorem phaseTransition_enthalpy_not_differentiable {ι : Type*} [Fintype ι]
    (P : PhaseTransitionSystem ι) (hjump : P.Hlow P.Tt ≠ P.Hhigh P.Tt) :
    ¬ DifferentiableAt ℝ P.enthalpy P.Tt := by
  intro hdiff
  have hcont : ContinuousAt P.enthalpy P.Tt := hdiff.continuousAt
  have heq : P.enthalpy =ᶠ[𝓝[<] P.Tt] P.Hlow := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PhaseTransitionSystem.enthalpy]
    exact if_pos hy
  have hleft : Tendsto P.enthalpy (𝓝[<] P.Tt) (𝓝 (P.Hlow P.Tt)) :=
    Tendsto.congr' heq.symm P.Hlow_tendsto
  have hright : Tendsto P.enthalpy (𝓝[<] P.Tt) (𝓝 (P.enthalpy P.Tt)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : P.enthalpy P.Tt = P.Hlow P.Tt := tendsto_nhds_unique hright hleft
  have hval : P.enthalpy P.Tt = P.Hhigh P.Tt := by
    simp [PhaseTransitionSystem.enthalpy]
  exact hjump (hval.symm.trans hlim).symm

end Kirchhoff
