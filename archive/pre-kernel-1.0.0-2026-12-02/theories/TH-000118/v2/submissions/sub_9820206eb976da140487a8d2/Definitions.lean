/-
  Theory TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  (反应焓与反应熵的 Kirchhoff 温度定律)
  Definitions module.

  Theory Card (statement_en):
  For a reaction at fixed pressure and fixed standard-state convention, define
  $\Delta_rC_p^\circ=\sum_i\nu_i C_{p,i}^\circ$. Then
  $(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ$ and
  $(\partial\Delta_rS^\circ/\partial T)_p=\Delta_rC_p^\circ/T$ for $T>0$.
  Therefore
  $\Delta_rH^\circ(T_2)=\Delta_rH^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)\,dT$
  and
  $\Delta_rS^\circ(T_2)=\Delta_rS^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)/T\,dT$.
  If a reactant or product changes phase in the interval, its transition
  enthalpy or entropy must be included explicitly rather than using one
  globally smooth heat-capacity function.

  Chinese statement (statement_zh):
  对恒压且标准态约定固定的反应,定义
  $\Delta_rC_p^\circ=\sum_i\nu_iC_{p,i}^\circ$。则 $T>0$ 时有
  $(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ$ 与
  $(\partial\Delta_rS^\circ/\partial T)_p=\Delta_rC_p^\circ/T$。因此
  $\Delta_rH^\circ(T_2)=\Delta_rH^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)\,dT$,
  $\Delta_rS^\circ(T_2)=\Delta_rS^\circ(T_1)+\int_{T_1}^{T_2}\Delta_rC_p^\circ(T)/T\,dT$。
  若区间内某反应物或产物发生相变,须显式加入相变焓或相变熵,不能使用一个全局光滑热容函数。

  Formalization notes.
  * The reaction heat capacity is defined exactly as the finite stoichiometric
    sum $\Delta_rC_p^\circ=\sum_i\nu_iC_{p,i}^\circ$ over a finite species
    index type.
  * The two temperature-derivative laws are the constitutive content of the
    reported theory.  They are kept as *explicit fields* of
    `KirchhoffSystem`; no thermodynamic derivation from a more fundamental
    model (chemical potentials, calorimetry, statistical mechanics) is
    claimed or hidden.  See report.json, premise_gaps.
  * The standard-state/pressure convention is fixed by working with a single
    reaction and single-valued functions of $T$; no pressure variable is
    introduced, matching the reported fixed-pressure scope.
  * For a phase transition at `Tt`, the two smooth branches and the explicit
    transition enthalpy/entropy are modelled as separate data
    (`PhaseTransitionSystem`).  The piecewise physical enthalpy
    `PhaseTransitionSystem.enthalpy` is *not* assumed differentiable at
    `Tt`; the branch limits at `Tt` are explicit fields.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib

namespace Kirchhoff

open Filter
open scoped BigOperators Topology

/-- The standard reaction heat capacity of a reaction with finite species
index type `ι`, stoichiometric coefficients `ν`, and standard molar heat
capacities `Cp`:
$$\Delta_rC_p^\circ(T)=\sum_i \nu_i\,C_{p,i}^\circ(T).$$
The sum is finite by the `Fintype` instance. -/
noncomputable def reactionHeatCapacity {ι : Type*} [Fintype ι]
    (ν : ι → ℝ) (Cp : ι → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ i, ν i * Cp i T

/-- A smooth standard-state model of a reaction at fixed pressure and fixed
standard-state convention, in a temperature interval without phase
transitions.

The fields `H` and `S` are the standard reaction enthalpy
$\Delta_rH^\circ$ and standard reaction entropy $\Delta_rS^\circ$ as
functions of temperature.  The two derivative laws of Kirchhoff,
$$(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ,
\qquad
(\partial\Delta_rS^\circ/\partial T)_p=\Delta_rC_p^\circ/T
\quad(T>0),$$
are explicit fields of the structure, stated in terms of the finite
stoichiometric sum `reactionHeatCapacity`.  Continuity of the reaction heat
capacity on the whole real line is assumed so that it is interval-integrable
on every compact temperature interval; physically only the restriction to
$T>0$ is used, and a function defined on $T>0$ can be extended arbitrarily
for $T\le 0$.

This structure is the form in which the reported constitutive assumptions
are preserved: no conclusion of the Theory Card is assumed as a theorem, and
no extra physical premise is hidden inside the definitions. -/
structure KirchhoffSystem (ι : Type*) [Fintype ι] where
  /-- Stoichiometric coefficients $\nu_i$ (negative for reactants). -/
  ν : ι → ℝ
  /-- Standard molar heat capacities $C_{p,i}^\circ(T)$. -/
  Cp : ι → ℝ → ℝ
  /-- Standard reaction enthalpy $\Delta_rH^\circ(T)$. -/
  H : ℝ → ℝ
  /-- Standard reaction entropy $\Delta_rS^\circ(T)$. -/
  S : ℝ → ℝ
  /-- Kirchhoff enthalpy law:
  $(\partial\Delta_rH^\circ/\partial T)_p=\Delta_rC_p^\circ$ for $T>0$. -/
  enthalpy_deriv : ∀ T : ℝ, 0 < T →
    HasDerivAt H (reactionHeatCapacity ν Cp T) T
  /-- Kirchhoff entropy law:
  $(\partial\Delta_rS^\circ/\partial T)_p=\Delta_rC_p^\circ/T$ for $T>0$. -/
  entropy_deriv : ∀ T : ℝ, 0 < T →
    HasDerivAt S (reactionHeatCapacity ν Cp T / T) T
  /-- Continuity of $\Delta_rC_p^\circ$ (used for interval integrability). -/
  deltaCp_continuous : Continuous (reactionHeatCapacity ν Cp)

/-- A standard-state model of a reaction that undergoes one phase transition
at temperature `Tt > 0` inside the temperature interval.

Below and above `Tt` the reaction enthalpy and entropy follow the smooth
branches `Hlow, Slow` and `Hhigh, Shigh`, with reaction heat capacities
`CpLow` and `CpHigh`.  The limits of the branches at `Tt` are explicit
fields, so that the transition enthalpy
$$\Delta_{\mathrm{tr}}H=H_{\mathrm{high}}(T_{\mathrm{tr}})-H_{\mathrm{low}}(T_{\mathrm{tr}})$$
and transition entropy
$$\Delta_{\mathrm{tr}}S=S_{\mathrm{high}}(T_{\mathrm{tr}})-S_{\mathrm{low}}(T_{\mathrm{tr}})$$
are well defined and appear explicitly in the integrated formulas, instead
of being absorbed into one globally smooth heat-capacity function. -/
structure PhaseTransitionSystem (ι : Type*) [Fintype ι] where
  /-- Transition temperature $T_{\mathrm{tr}}>0$. -/
  Tt : ℝ
  /-- Positivity of the transition temperature. -/
  Tt_pos : 0 < Tt
  /-- Stoichiometric coefficients $\nu_i$. -/
  ν : ι → ℝ
  /-- Standard molar heat capacities of the low-temperature branch. -/
  CpLow : ι → ℝ → ℝ
  /-- Standard molar heat capacities of the high-temperature branch. -/
  CpHigh : ι → ℝ → ℝ
  /-- Standard reaction enthalpy on the low-temperature branch. -/
  Hlow : ℝ → ℝ
  /-- Standard reaction enthalpy on the high-temperature branch. -/
  Hhigh : ℝ → ℝ
  /-- Standard reaction entropy on the low-temperature branch. -/
  Slow : ℝ → ℝ
  /-- Standard reaction entropy on the high-temperature branch. -/
  Shigh : ℝ → ℝ
  /-- Left limit of the low-temperature enthalpy branch at `Tt`. -/
  Hlow_tendsto : Tendsto Hlow (𝓝[<] Tt) (𝓝 (Hlow Tt))
  /-- Right limit of the high-temperature enthalpy branch at `Tt`. -/
  Hhigh_tendsto : Tendsto Hhigh (𝓝[>] Tt) (𝓝 (Hhigh Tt))
  /-- Left limit of the low-temperature entropy branch at `Tt`. -/
  Slow_tendsto : Tendsto Slow (𝓝[<] Tt) (𝓝 (Slow Tt))
  /-- Right limit of the high-temperature entropy branch at `Tt`. -/
  Shigh_tendsto : Tendsto Shigh (𝓝[>] Tt) (𝓝 (Shigh Tt))
  /-- Continuity of the low-branch reaction heat capacity. -/
  cpLow_continuous : Continuous (reactionHeatCapacity ν CpLow)
  /-- Continuity of the high-branch reaction heat capacity. -/
  cpHigh_continuous : Continuous (reactionHeatCapacity ν CpHigh)
  /-- Kirchhoff enthalpy law on the low-temperature branch. -/
  enthalpy_deriv_low : ∀ T : ℝ, 0 < T → T < Tt →
    HasDerivAt Hlow (reactionHeatCapacity ν CpLow T) T
  /-- Kirchhoff enthalpy law on the high-temperature branch. -/
  enthalpy_deriv_high : ∀ T : ℝ, Tt < T →
    HasDerivAt Hhigh (reactionHeatCapacity ν CpHigh T) T
  /-- Kirchhoff entropy law on the low-temperature branch. -/
  entropy_deriv_low : ∀ T : ℝ, 0 < T → T < Tt →
    HasDerivAt Slow (reactionHeatCapacity ν CpLow T / T) T
  /-- Kirchhoff entropy law on the high-temperature branch. -/
  entropy_deriv_high : ∀ T : ℝ, Tt < T →
    HasDerivAt Shigh (reactionHeatCapacity ν CpHigh T / T) T

/-- The piecewise physical reaction enthalpy associated with a
`PhaseTransitionSystem`: the low branch for `T < Tt`, the high branch at and
above `Tt`.  At `Tt` the value is the high-branch value; the jump is
measured by `PhaseTransitionSystem.transitionEnthalpy`. -/
noncomputable def PhaseTransitionSystem.enthalpy {ι : Type*} [Fintype ι]
    (P : PhaseTransitionSystem ι) : ℝ → ℝ :=
  fun T => if T < P.Tt then P.Hlow T else P.Hhigh T

/-- The explicit transition enthalpy at the phase transition,
$\Delta_{\mathrm{tr}}H=H_{\mathrm{high}}(T_{\mathrm{tr}})-H_{\mathrm{low}}(T_{\mathrm{tr}})$. -/
noncomputable def PhaseTransitionSystem.transitionEnthalpy {ι : Type*} [Fintype ι]
    (P : PhaseTransitionSystem ι) : ℝ :=
  P.Hhigh P.Tt - P.Hlow P.Tt

/-- The explicit transition entropy at the phase transition,
$\Delta_{\mathrm{tr}}S=S_{\mathrm{high}}(T_{\mathrm{tr}})-S_{\mathrm{low}}(T_{\mathrm{tr}})$. -/
noncomputable def PhaseTransitionSystem.transitionEntropy {ι : Type*} [Fintype ι]
    (P : PhaseTransitionSystem ι) : ℝ :=
  P.Shigh P.Tt - P.Slow P.Tt

end Kirchhoff
