/-
  Interface copy of the accepted left formalization (verbatim declarations and proofs).

  theory_no: TH-000266
  version: 1
  submission_id: sub_8f7863ded28da7885ae59cac

  Only local `import` lines between this artifact's own modules are removed and
  external imports are hoisted below; each source file's body is placed in its own
  anonymous `section ... end` so file-local `variable`, `open`, and `set_option`
  scopes are preserved exactly. Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.StatMech
import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/- ---- Source file: Definitions.lean ---- -/
section
/-!
# Isothermal–Isobaric Enthalpy Response and Fluctuations (TH-000266) — Definitions

This module defines the objects named in the Theory Card:

* `NPT.inverseTemperature` — `β = 1 / (kB * T)` in `J⁻¹`, with `kB` in `J·K⁻¹`
  and `T` in `K`.
* `NPT.microEnthalpy` — microscopic enthalpy `𝓗(Γ, V) = E_N(Γ) + p * V` in `J`.
* `NPT.FiberedNPT` — a classical `N`-particle isothermal–isobaric phase-space
  model: for each volume `V` in `m³`, a configuration space `Γ V = Γ_N(V)` with
  normalized phase-space measure `dΓ` and internal energy `E_N(Γ)` in `J`.
* `NPT.FiberedNPT.canonicalZ` — dimensionless canonical partition function
  `Z_N(V, β) = ∫_{Γ_N(V)} exp(-β * E_N(Γ)) dΓ`.
* `NPT.FiberedNPT.nptDelta` — NPT partition function
  `Δ_N(β, p) = V₀⁻¹ * ∫_{V ∈ (0, ∞)} Z_N(V, β) * exp(-β * p * V) dV`,
  where `V₀` is a fixed reference volume in `m³`, independent of `β` and `p`.
* `NPT.FiberedNPT.nptDensity`, `meanEnthalpy`, `secondMomentEnthalpy`,
  `varEnthalpy`, `logDelta`, `heatCapacityP` — normalized NPT weight, its first
  and second enthalpy moments, enthalpy variance, `ln Δ_N`, and constant-pressure
  heat capacity `C_p = (∂⟨𝓗⟩ / ∂T)_{N,p}` in `J·K⁻¹`.

The general Boltzmann-weighted definitions on an arbitrary measure space
(`nptWeight`, `nptZ`, `nptM1`, `nptM2`, `nptMeanH`, `nptSecondMomentH`, `nptVarH`,
`nptLogZ`) provide the reusable cumulant interface underlying the NPT identities.

本模块定义理论卡 TH-000266 中的对象：逆温 `β = 1/(kB*T)`、微观焓
`𝓗(Γ, V) = E_N(Γ) + pV`、纤维化经典 NPT 相空间模型 `FiberedNPT`、无量纲正则配分函数
`Z_N(V, β)`、NPT 配分函数 `Δ_N(β, p) = V₀⁻¹ ∫₀^∞ Z_N(V, β) exp(-β p V) dV`、
归一化 NPT 权重、焓的一阶与二阶矩、焓方差、`ln Δ_N` 以及定压热容
`C_p = (∂⟨𝓗⟩/∂T)_{N,p}`。一般测度空间上的 Boltzmann 权重定义为累积量恒等式提供公共接口。
-/

noncomputable section

open MeasureTheory

namespace NPT

/-! ## Temperature, inverse temperature, and microscopic enthalpy -/

/-- Inverse temperature `β = 1 / (kB * T)`, in `J⁻¹`, where `kB` is in `J·K⁻¹`
    and `T` is in `K`.

    逆温 `β = 1 / (kB * T)`，单位 `J⁻¹`，其中 `kB` 以 `J·K⁻¹` 计，`T` 以 `K` 计。 -/
def inverseTemperature (kB T : ℝ) : ℝ :=
  1 / (kB * T)

/-- Microscopic enthalpy `𝓗(Γ, V) = E_N(Γ) + p * V` in `J`, where `E` is the
    internal energy `E_N(Γ)` in `J`, `V` is the volume in `m³`, and `p` is the
    pressure in `Pa`.

    微观焓 `𝓗(Γ, V) = E_N(Γ) + p * V`，单位 `J`；`E` 为内能 `E_N(Γ)`（`J`），
    `V` 为体积（`m³`），`p` 为压力（`Pa`）。 -/
def microEnthalpy (p V E : ℝ) : ℝ :=
  E + p * V

/-! ## General Boltzmann-weighted ensemble on a measure space -/

section GeneralEnsemble

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Unnormalized Boltzmann weight `exp(-β * 𝓗)` at inverse temperature `β` and
    fixed pressure `p`.

    固定压力 `p` 时未归一化的 Boltzmann 权重 `exp(-β * 𝓗)`。 -/
def nptWeight (E V : Ω → ℝ) (β p : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(β * microEnthalpy p (V ω) (E ω)))

/-- Partition integral `Z(β, p) = ∫ exp(-β * 𝓗) dμ`.

    配分积分 `Z(β, p) = ∫ exp(-β * 𝓗) dμ`。 -/
def nptZ (μ : Measure Ω) (E V : Ω → ℝ) (β p : ℝ) : ℝ :=
  ∫ ω, nptWeight E V β p ω ∂μ

/-- First unnormalized enthalpy moment `M₁(β, p) = ∫ 𝓗 * exp(-β * 𝓗) dμ`.

    未归一化的一阶焓矩 `M₁(β, p) = ∫ 𝓗 * exp(-β * 𝓗) dμ`。 -/
def nptM1 (μ : Measure Ω) (E V : Ω → ℝ) (β p : ℝ) : ℝ :=
  ∫ ω, microEnthalpy p (V ω) (E ω) * nptWeight E V β p ω ∂μ

/-- Second unnormalized enthalpy moment `M₂(β, p) = ∫ 𝓗² * exp(-β * 𝓗) dμ`.

    未归一化的二阶焓矩 `M₂(β, p) = ∫ 𝓗² * exp(-β * 𝓗) dμ`。 -/
def nptM2 (μ : Measure Ω) (E V : Ω → ℝ) (β p : ℝ) : ℝ :=
  ∫ ω, (microEnthalpy p (V ω) (E ω)) ^ 2 * nptWeight E V β p ω ∂μ

/-- Normalized mean enthalpy `⟨𝓗⟩ = M₁ / Z`.

    归一化平均焓 `⟨𝓗⟩ = M₁ / Z`。 -/
def nptMeanH (μ : Measure Ω) (E V : Ω → ℝ) (β p : ℝ) : ℝ :=
  nptM1 μ E V β p / nptZ μ E V β p

/-- Normalized second moment of enthalpy `⟨𝓗²⟩ = M₂ / Z`.

    归一化焓二阶矩 `⟨𝓗²⟩ = M₂ / Z`。 -/
def nptSecondMomentH (μ : Measure Ω) (E V : Ω → ℝ) (β p : ℝ) : ℝ :=
  nptM2 μ E V β p / nptZ μ E V β p

/-- Enthalpy variance `Var(𝓗) = ⟨𝓗²⟩ - ⟨𝓗⟩²`.

    焓方差 `Var(𝓗) = ⟨𝓗²⟩ - ⟨𝓗⟩²`。 -/
def nptVarH (μ : Measure Ω) (E V : Ω → ℝ) (β p : ℝ) : ℝ :=
  nptSecondMomentH μ E V β p - (nptMeanH μ E V β p) ^ 2

/-- Log-partition function `ln Z(β, p)` at fixed `p`.

    固定 `p` 时的对数配分函数 `ln Z(β, p)`。 -/
def nptLogZ (μ : Measure Ω) (E V : Ω → ℝ) (p β : ℝ) : ℝ :=
  Real.log (nptZ μ E V β p)

end GeneralEnsemble

/-! ## Fibered classical NPT phase-space ensemble -/

/-- Classical `N`-particle isothermal–isobaric phase-space model.

    * `Γ V` is the configuration space `Γ_N(V)` at volume `V` (in `m³`);
    * `phaseMeasure V` is the conventional normalized phase-space measure `dΓ`;
    * `energy V γ` is the internal energy `E_N(Γ)` in `J`.

    All fiber data depend on the fixed particle number `N`; no assertion is made
    about any molecular-dynamics barostat or thermodynamic-limit phase transitions.

    经典 `N` 粒子等温等压相空间模型：`Γ V` 为体积 `V`（`m³`）下的构型空间 `Γ_N(V)`，
    `phaseMeasure V` 为通常的归一化相空间测度 `dΓ`，`energy V γ` 为内能 `E_N(Γ)`（`J`）。
    所有纤维数据均对应固定的粒子数 `N`；本接口不对任何分子动力学恒压算法或热力学极限相变作断言。 -/
structure FiberedNPT where
  /-- Configuration space `Γ_N(V)` at volume `V`. -/
  Γ : ℝ → Type u
  /-- Measurable space structure on each fiber `Γ_N(V)`. -/
  mspace : ∀ V, MeasurableSpace (Γ V)
  /-- Normalized phase-space measure `dΓ` on `Γ_N(V)`. -/
  phaseMeasure : ∀ V, @Measure (Γ V) (mspace V)
  /-- Internal energy `E_N(Γ)` in `J`. -/
  energy : ∀ V, Γ V → ℝ

attribute [instance] FiberedNPT.mspace

namespace FiberedNPT

variable (F : FiberedNPT)

/-- Dimensionless canonical partition function
    `Z_N(V, β) = ∫_{Γ_N(V)} exp(-β * E_N(Γ)) dΓ`.

    无量纲正则配分函数 `Z_N(V, β) = ∫_{Γ_N(V)} exp(-β * E_N(Γ)) dΓ`。 -/
def canonicalZ (V β : ℝ) : ℝ :=
  ∫ γ, Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)

/-- Unnormalized volume integral
    `∫_{V ∈ (0, ∞)} Z_N(V, β) * exp(-β * p * V) dV`.

    未归一化的体积积分 `∫_{V ∈ (0, ∞)} Z_N(V, β) * exp(-β * p * V) dV`。 -/
def weightIntegral (β p : ℝ) : ℝ :=
  ∫ V in Set.Ioi 0, F.canonicalZ V β * Real.exp (-(β * p * V))

/-- Isothermal–isobaric partition function
    `Δ_N(β, p) = V₀⁻¹ * ∫_{V ∈ (0, ∞)} Z_N(V, β) * exp(-β * p * V) dV`,
    with `V₀` a fixed reference volume (in `m³`) independent of `β` and `p`.

    等温等压配分函数 `Δ_N(β, p) = V₀⁻¹ * ∫₀^∞ Z_N(V, β) * exp(-β * p * V) dV`，
    其中 `V₀` 为不依赖于 `β` 和 `p` 的固定参考体积（`m³`）。 -/
def nptDelta (V₀ β p : ℝ) : ℝ :=
  V₀⁻¹ * F.weightIntegral β p

/-- Microscopic enthalpy `𝓗(Γ, V) = E_N(Γ) + p * V` in `J` on the fiber at `V`.

    体积 `V` 纤维上的微观焓 `𝓗(Γ, V) = E_N(Γ) + p * V`，单位 `J`。 -/
def microEnthalpy (p : ℝ) (V : ℝ) (γ : F.Γ V) : ℝ :=
  NPT.microEnthalpy p V (F.energy V γ)

/-- Inner first moment integral at volume `V`:
    `∫_{Γ_N(V)} 𝓗(Γ, V) * exp(-β * E_N(Γ)) dΓ`.

    体积 `V` 处的内层一阶矩积分 `∫_{Γ_N(V)} 𝓗(Γ, V) * exp(-β * E_N(Γ)) dΓ`。 -/
def innerM1 (V β p : ℝ) : ℝ :=
  ∫ γ, F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)

/-- Inner second moment integral at volume `V`:
    `∫_{Γ_N(V)} 𝓗(Γ, V)² * exp(-β * E_N(Γ)) dΓ`.

    体积 `V` 处的内层二阶矩积分 `∫_{Γ_N(V)} 𝓗(Γ, V)² * exp(-β * E_N(Γ)) dΓ`。 -/
def innerM2 (V β p : ℝ) : ℝ :=
  ∫ γ, (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)

/-- Unnormalized first enthalpy moment volume integral
    `∫₀^∞ (∫_{Γ_N(V)} 𝓗 * exp(-β * E_N) dΓ) * exp(-β * p * V) dV`.

    未归一化的一阶焓矩体积积分。 -/
def firstMomentIntegral (β p : ℝ) : ℝ :=
  ∫ V in Set.Ioi 0, F.innerM1 V β p * Real.exp (-(β * p * V))

/-- Unnormalized second enthalpy moment volume integral
    `∫₀^∞ (∫_{Γ_N(V)} 𝓗² * exp(-β * E_N) dΓ) * exp(-β * p * V) dV`.

    未归一化的二阶焓矩体积积分。 -/
def secondMomentIntegral (β p : ℝ) : ℝ :=
  ∫ V in Set.Ioi 0, F.innerM2 V β p * Real.exp (-(β * p * V))

/-- Normalized NPT weight
    `w(Γ, V) = (V₀ * Δ_N(β, p))⁻¹ * exp(-β * 𝓗(Γ, V))`.

    归一化 NPT 权重 `w(Γ, V) = (V₀ * Δ_N(β, p))⁻¹ * exp(-β * 𝓗(Γ, V))`。 -/
def nptDensity (V₀ β p : ℝ) (V : ℝ) (γ : F.Γ V) : ℝ :=
  (V₀ * F.nptDelta V₀ β p)⁻¹ * Real.exp (-(β * F.microEnthalpy p V γ))

/-- Mean microscopic enthalpy `⟨𝓗⟩ = ∫₀^∞ ∫_{Γ_N(V)} 𝓗 * w(Γ, V) dΓ dV` in `J`.

    平均微观焓 `⟨𝓗⟩ = ∫₀^∞ ∫_{Γ_N(V)} 𝓗 * w(Γ, V) dΓ dV`，单位 `J`。 -/
def meanEnthalpy (V₀ β p : ℝ) : ℝ :=
  ∫ V in Set.Ioi 0, ∫ γ, F.microEnthalpy p V γ * F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)

/-- Second moment of microscopic enthalpy `⟨𝓗²⟩` in `J²`.

    微观焓的二阶矩 `⟨𝓗²⟩`，单位 `J²`。 -/
def secondMomentEnthalpy (V₀ β p : ℝ) : ℝ :=
  ∫ V in Set.Ioi 0, ∫ γ, (F.microEnthalpy p V γ) ^ 2 * F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)

/-- Enthalpy variance `Var(𝓗) = ⟨𝓗²⟩ - ⟨𝓗⟩²` in `J²`.

    焓方差 `Var(𝓗) = ⟨𝓗²⟩ - ⟨𝓗⟩²`，单位 `J²`。 -/
def varEnthalpy (V₀ β p : ℝ) : ℝ :=
  F.secondMomentEnthalpy V₀ β p - (F.meanEnthalpy V₀ β p) ^ 2

/-- Log-partition function `ln Δ_N(β, p)` at fixed `p` and `V₀`.

    固定 `p` 与 `V₀` 时的对数配分函数 `ln Δ_N(β, p)`。 -/
def logDelta (V₀ p β : ℝ) : ℝ :=
  Real.log (F.nptDelta V₀ β p)

/-- Constant-pressure heat capacity
    `C_p = (∂⟨𝓗⟩ / ∂T)_{N,p} = d/dT [⟨𝓗⟩(1 / (kB * T))]` in `J·K⁻¹`,
    holding `N`, `p`, and `V₀` fixed.

    定压热容 `C_p = (∂⟨𝓗⟩ / ∂T)_{N,p} = d/dT [⟨𝓗⟩(1 / (kB * T))]`，单位 `J·K⁻¹`，
    求导时保持 `N`、`p` 与 `V₀` 固定。 -/
def heatCapacityP (kB V₀ p T : ℝ) : ℝ :=
  deriv (fun T' => F.meanEnthalpy V₀ (inverseTemperature kB T') p) T

/-- Unit and reference conventions for the NPT ensemble, recorded with the shared
    kernel type `ChemLean.Kernel.QuantityConvention`.

    使用共享 kernel 类型 `ChemLean.Kernel.QuantityConvention` 记录的 NPT 系综单位与参考约定。 -/
def quantityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "Z_N, Δ_N, 𝓗, β, p, V, V₀, T, kB, C_p"
  unit := "coherent-SI: V,V₀ in m^3; E,𝓗 in J; p in Pa; β in J^-1; kB,C_p in J*K^-1; T in K; Z_N,Δ_N dimensionless"
  reference := "fixed N and p; fixed reference volume V₀ independent of β and p; normalized phase-space measure dΓ"

end FiberedNPT

end NPT
end


/- ---- Source file: Proofs/Cumulants.lean ---- -/
section
/-!
# Boltzmann Cumulants, Variance Non-Negativity, and the Temperature Chain Rule

This file proves the measure-space and one-variable calculus core of the NPT
fluctuation–response identities:

* `NPT.hasDerivAt_log_partition` — if `W' = -M₁` on an open neighborhood of `β`
  and `W ≠ 0` there, then `d/dβ ln W = -(M₁ / W)`.
* `NPT.hasDerivAt_deriv_log_partition` — if additionally `M₁' = -M₂` at `β`,
  then `d/dβ [d/dβ ln W] = M₂ / W - (M₁ / W)²`.
* `NPT.variance_eq_centered_div` and `NPT.variance_nonneg_of_integrable` —
  for a nonnegative weight `w` with finite zeroth, first, and second moments and
  `0 < ∫ w`, the variance `M₂/Z - (M₁/Z)²` equals the normalized centered second
  moment `∫ (H - M₁/Z)² w / Z` and is therefore nonnegative.
* `NPT.hasDerivAt_inverseTemperature` and `NPT.hasDerivAt_heatCapacity_of_mean` —
  the chain rule `dβ/dT = -1/(kB * T²)` turning `∂⟨𝓗⟩/∂β = -Var(𝓗)` into
  `C_p = Var(𝓗) / (kB * T²)`.

本文件证明 NPT 涨落–响应恒等式的测度论与单变量微积分核心：Boltzmann 配分函数的
一阶、二阶对数导数（累积量），由中心化二阶矩积分非负性得到方差非负，以及由
`dβ/dT = -1/(kB*T²)` 将 `∂⟨𝓗⟩/∂β = -Var(𝓗)` 转化为 `C_p = Var(𝓗)/(kB*T²)` 的链式法则。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

/-! ## First and second logarithmic derivatives of a Boltzmann partition function -/

/-- If `W` has derivative `-M₁` on an open neighborhood `s` of `β` and `W` is
    nonzero on `s`, then `ln ∘ W` has derivative `-(M₁ β / W β)` at `β`.

    若 `W` 在 `β` 的某开邻域 `s` 上以 `-M₁` 为导数且在该邻域上非零，则 `ln ∘ W`
    在 `β` 处的导数为 `-(M₁ β / W β)`。 -/
theorem hasDerivAt_log_partition {W M1 : ℝ → ℝ} {β : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (_hso : IsOpen s)
    (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b) :
    HasDerivAt (fun b => Real.log (W b)) (-(M1 β / W β)) β := by
  have hβ : β ∈ s := mem_of_mem_nhds hs
  have h := (h1 β hβ).log (hW β hβ)
  simpa only [neg_div] using h

/-- On the open neighborhood `s`, the derivative of `ln ∘ W` equals `-(M₁ / W)`.

    在开邻域 `s` 上，`ln ∘ W` 的导数等于 `-(M₁ / W)`。 -/
theorem deriv_log_partition_mem {W M1 : ℝ → ℝ} {s : Set ℝ}
    (hso : IsOpen s) (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b)
    {b : ℝ} (hb : b ∈ s) :
    deriv (fun b' => Real.log (W b')) b = -(M1 b / W b) := by
  have hs_b : s ∈ 𝓝 b := hso.mem_nhds hb
  have h := (h1 b hb).log (hW b hb)
  simpa only [neg_div] using h.deriv

/-- Second logarithmic derivative of a Boltzmann partition function:
    if `W' = -M₁` on an open neighborhood `s` of `β` with `W ≠ 0` on `s`, and
    `M₁' = -M₂` at `β`, then `d/dβ [d/dβ ln W] = M₂/W - (M₁/W)²` at `β`.

    Boltzmann 配分函数的二阶对数导数：若在 `β` 的开邻域 `s` 上 `W' = -M₁` 且 `W ≠ 0`，
    且在 `β` 处 `M₁' = -M₂`，则在 `β` 处 `d/dβ [d/dβ ln W] = M₂/W - (M₁/W)²`。 -/
theorem hasDerivAt_deriv_log_partition {W M1 M2 : ℝ → ℝ} {β : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b)
    (h2 : HasDerivAt M1 (-M2 β) β) :
    HasDerivAt (deriv (fun b => Real.log (W b)))
      (M2 β / W β - (M1 β / W β) ^ 2) β := by
  have hβ : β ∈ s := mem_of_mem_nhds hs
  have hWβ : W β ≠ 0 := hW β hβ
  have hdiv := h2.div (h1 β hβ) hWβ
  have hneg := hdiv.neg
  have hderiv_eq : deriv (fun b => Real.log (W b)) =ᶠ[𝓝 β] fun b => -(M1 b / W b) := by
    filter_upwards [hs] with b hb
    exact deriv_log_partition_mem hso hW h1 hb
  have hcongr := hneg.congr_of_eventuallyEq hderiv_eq
  have hval : -((-M2 β * W β - M1 β * -M1 β) / W β ^ 2) =
      M2 β / W β - (M1 β / W β) ^ 2 := by
    field_simp
    ring
  rw [hval] at hcongr
  simpa only [Pi.neg_apply, Pi.div_apply] using hcongr

/-- Combining the first and second logarithmic derivative identities gives
    `∂β ⟨𝓗⟩ = -Var(𝓗)` at `β`.

    结合一阶与二阶对数导数恒等式可得 `∂β ⟨𝓗⟩ = -Var(𝓗)`。 -/
theorem hasDerivAt_meanH_of_boltzmann {W M1 M2 : ℝ → ℝ} {β : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (_hso : IsOpen s)
    (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b)
    (h2 : HasDerivAt M1 (-M2 β) β) :
    HasDerivAt (fun b => M1 b / W b) (-(M2 β / W β - (M1 β / W β) ^ 2)) β := by
  have hβ : β ∈ s := mem_of_mem_nhds hs
  have hWβ : W β ≠ 0 := hW β hβ
  have hdiv := h2.div (h1 β hβ) hWβ
  have hval : (-M2 β * W β - M1 β * -M1 β) / W β ^ 2 =
      -(M2 β / W β - (M1 β / W β) ^ 2) := by
    field_simp
    ring
  rw [hval] at hdiv
  exact hdiv

/-! ## Variance as a normalized centered second moment -/

/-- Expansion of the centered second moment under a nonnegative weight:
    `∫ (H - c)² w = ∫ H² w - 2 c ∫ H w + c² ∫ w`.

    非负权重下中心化二阶矩的展开式：`∫ (H - c)² w = ∫ H² w - 2 c ∫ H w + c² ∫ w`。 -/
theorem integral_centered_sq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H w : Ω → ℝ} {c : ℝ}
    (hInt0 : Integrable w μ)
    (hInt1 : Integrable (fun ω => H ω * w ω) μ)
    (hInt2 : Integrable (fun ω => (H ω) ^ 2 * w ω) μ) :
    (∫ ω, (H ω - c) ^ 2 * w ω ∂μ) =
      (∫ ω, (H ω) ^ 2 * w ω ∂μ) - 2 * c * (∫ ω, H ω * w ω ∂μ) +
        c ^ 2 * (∫ ω, w ω ∂μ) := by
  have hfun : (fun ω => (H ω - c) ^ 2 * w ω) =
      fun ω => ((H ω) ^ 2 * w ω - (2 * c) * (H ω * w ω)) + c ^ 2 * w ω := by
    funext ω
    ring
  rw [hfun, integral_add (f := fun ω => (H ω) ^ 2 * w ω - (2 * c) * (H ω * w ω))
      (g := fun ω => c ^ 2 * w ω) (by exact hInt2.sub (hInt1.const_mul (2 * c)))
      (hInt0.const_mul (c ^ 2)),
    integral_sub hInt2 (hInt1.const_mul (2 * c)), integral_const_mul, integral_const_mul]

/-- The variance `M₂/Z - (M₁/Z)²` equals the centered second moment divided by `Z`.

    方差 `M₂/Z - (M₁/Z)²` 等于中心化二阶矩除以 `Z`。 -/
theorem variance_eq_centered_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H w : Ω → ℝ}
    (hZ : (∫ ω, w ω ∂μ) ≠ 0)
    (hInt0 : Integrable w μ)
    (hInt1 : Integrable (fun ω => H ω * w ω) μ)
    (hInt2 : Integrable (fun ω => (H ω) ^ 2 * w ω) μ) :
    (∫ ω, (H ω) ^ 2 * w ω ∂μ) / (∫ ω, w ω ∂μ) -
        ((∫ ω, H ω * w ω ∂μ) / (∫ ω, w ω ∂μ)) ^ 2 =
      (∫ ω, (H ω - (∫ ω, H ω * w ω ∂μ) / (∫ ω, w ω ∂μ)) ^ 2 * w ω ∂μ) /
        (∫ ω, w ω ∂μ) := by
  rw [integral_centered_sq_mul hInt0 hInt1 hInt2]
  field_simp
  ring

/-- Non-negativity of the Boltzmann-weighted variance from finiteness of the
    first and second moments and positivity of the partition integral.

    由一阶、二阶矩有限及配分积分为正，证明 Boltzmann 加权方差非负。 -/
theorem variance_nonneg_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H w : Ω → ℝ}
    (hw : 0 ≤ w) (hZ : 0 < ∫ ω, w ω ∂μ)
    (hInt0 : Integrable w μ)
    (hInt1 : Integrable (fun ω => H ω * w ω) μ)
    (hInt2 : Integrable (fun ω => (H ω) ^ 2 * w ω) μ) :
    0 ≤ (∫ ω, (H ω) ^ 2 * w ω ∂μ) / (∫ ω, w ω ∂μ) -
        ((∫ ω, H ω * w ω ∂μ) / (∫ ω, w ω ∂μ)) ^ 2 := by
  rw [variance_eq_centered_div (ne_of_gt hZ) hInt0 hInt1 hInt2]
  apply div_nonneg _ (le_of_lt hZ)
  apply integral_nonneg
  intro ω
  exact mul_nonneg (sq_nonneg _) (hw ω)

/-! ## Temperature chain rule for `C_p` -/

/-- Derivative of the inverse temperature `β(T) = 1 / (kB * T)`:
    `dβ/dT = -1 / (kB * T²)`.

    逆温 `β(T) = 1 / (kB * T)` 的导数：`dβ/dT = -1 / (kB * T²)`。 -/
theorem hasDerivAt_inverseTemperature {kB T : ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T' => inverseTemperature kB T') (-1 / (kB * T ^ 2)) T := by
  have hlin : HasDerivAt (fun T' => kB * T') kB T := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id T).const_mul kB
  have h := (hasDerivAt_const T (1 : ℝ)).div hlin (mul_ne_zero hkB hT)
  have hval : (0 * (kB * T) - 1 * kB) / (kB * T) ^ 2 = -1 / (kB * T ^ 2) := by
    field_simp
    ring
  rw [hval] at h
  exact h

/-- Chain rule from `∂⟨𝓗⟩/∂β = -Var(𝓗)` at `β = 1/(kB * T)` to
    `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗) / (kB * T²)`.

    由 `β = 1/(kB*T)` 处的 `∂⟨𝓗⟩/∂β = -Var(𝓗)` 经链式法则得到
    `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`。 -/
theorem hasDerivAt_heatCapacity_of_mean {meanH : ℝ → ℝ} {VarH kB T β : ℝ}
    (hmean : HasDerivAt meanH (-VarH) β) (hβ : β = inverseTemperature kB T)
    (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (fun T' => meanH (inverseTemperature kB T'))
      (VarH / (kB * T ^ 2)) T := by
  subst hβ
  have hβderiv := hasDerivAt_inverseTemperature (ne_of_gt hkB) (ne_of_gt hT)
  have hcomp := hmean.comp T hβderiv
  have hval : -VarH * (-1 / (kB * T ^ 2)) = VarH / (kB * T ^ 2) := by
    field_simp
  rwa [hval] at hcomp

end NPT
end


/- ---- Source file: Proofs/Parametric.lean ---- -/
section
/-!
# Parametric Differentiation and Normalized NPT Moments

This file connects the normalized NPT weight on `FiberedNPT` with the
unnormalized volume integrals and establishes differentiation under the
phase-space (`dΓ`) and volume (`dV`) integral signs from explicit local
domination bounds via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

Main results:

* `FiberedNPT.meanEnthalpy_eq_div`, `FiberedNPT.secondMomentEnthalpy_eq_div` —
  the normalized first and second enthalpy moments equal `M₁ / Z` and `M₂ / Z`.
* `FiberedNPT.integral_nptDensity_eq_one` — normalization of the NPT weight.
* `FiberedNPT.varEnthalpy_nonneg` — `0 ≤ Var(𝓗)` from integrability of the
  zeroth, first, and second moments.
* `FiberedNPT.hasDerivAt_weightIntegral_of_dominated` and
  `FiberedNPT.hasDerivAt_firstMomentIntegral_of_dominated` — differentiation
  under the volume integral sign with fixed `p`, giving `W' = -M₁` and `M₁' = -M₂`.

本文件将 `FiberedNPT` 上的归一化 NPT 权重与未归一化体积积分联系起来，并由显式局部控制函数
经 `hasDerivAt_integral_of_dominated_loc_of_deriv_le` 建立相空间积分（`dΓ`）与体积积分（`dV`）
的积分号下求导：证明归一化一阶、二阶焓矩等于 `M₁/Z`、`M₂/Z`，NPT 权重归一化，`Var(𝓗) ≥ 0`，
以及固定 `p` 时 `W' = -M₁` 与 `M₁' = -M₂`。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

/-! ## Pointwise derivatives of Boltzmann factors -/

/-- Pointwise derivative of `b ↦ exp(-(b * E))`. -/
theorem hasDerivAt_boltzmann_exp (E b : ℝ) :
    HasDerivAt (fun b' => Real.exp (-(b' * E))) (-(E * Real.exp (-(b * E)))) b := by
  have hlin := ((hasDerivAt_id b).mul_const E).neg
  have h := hlin.exp
  convert h using 1 <;> simp [mul_comm]

/-- Pointwise derivative of `b ↦ exp(-(b * p * V))` at fixed `p` and `V`. -/
theorem hasDerivAt_volume_exp (p V b : ℝ) :
    HasDerivAt (fun b' => Real.exp (-(b' * p * V))) (-(p * V * Real.exp (-(b * p * V)))) b := by
  have hlin := (((hasDerivAt_id b).mul_const p).mul_const V).neg
  have h := hlin.exp
  convert h using 1 <;> simp [mul_comm]

/-- Pointwise derivative of `b ↦ H * exp(-(b * E))`. -/
theorem hasDerivAt_moment_integrand (H E b : ℝ) :
    HasDerivAt (fun b' => H * Real.exp (-(b' * E)))
      (-(H * E * Real.exp (-(b * E)))) b := by
  have h := (hasDerivAt_boltzmann_exp E b).const_mul H
  convert h using 1
  ring

/-! ## Normalized NPT weight and moment identities -/

namespace FiberedNPT

variable (F : FiberedNPT)

/-- Splitting the Boltzmann factor of the microscopic enthalpy:
    `exp(-β * 𝓗) = exp(-β * E_N) * exp(-β * p * V)`. -/
theorem exp_microEnthalpy (p V β : ℝ) (γ : F.Γ V) :
    Real.exp (-(β * F.microEnthalpy p V γ)) =
      Real.exp (-(β * F.energy V γ)) * Real.exp (-(β * p * V)) := by
  rw [← Real.exp_add]
  congr 1
  unfold microEnthalpy NPT.microEnthalpy
  ring

/-- For nonzero reference volume `V₀`, `V₀ * Δ_N(β, p)` equals the unnormalized
    volume integral `Z(β, p)`. -/
theorem V₀_mul_nptDelta {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p : ℝ) :
    V₀ * F.nptDelta V₀ β p = F.weightIntegral β p := by
  unfold nptDelta
  rw [← mul_assoc, mul_inv_cancel₀ hV₀, one_mul]

/-- Positivity of `Δ_N` is equivalent to positivity of the unnormalized volume
    integral when `V₀ > 0`. -/
theorem nptDelta_pos_iff_weightIntegral_pos {V₀ : ℝ} (hV₀ : 0 < V₀) (β p : ℝ) :
    0 < F.nptDelta V₀ β p ↔ 0 < F.weightIntegral β p := by
  unfold nptDelta
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hV₀)

/-- The normalized NPT density factors out the inverse partition integral. -/
theorem nptDensity_eq (F : FiberedNPT) {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p V : ℝ) (γ : F.Γ V) :
    F.nptDensity V₀ β p V γ =
      (F.weightIntegral β p)⁻¹ *
        (Real.exp (-(β * F.energy V γ)) * Real.exp (-(β * p * V))) := by
  unfold nptDensity
  rw [V₀_mul_nptDelta F hV₀, exp_microEnthalpy]

/-- The normalized mean enthalpy equals `M₁(β, p) / Z(β, p)`. -/
theorem meanEnthalpy_eq_div {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p : ℝ) :
    F.meanEnthalpy V₀ β p = F.firstMomentIntegral β p / F.weightIntegral β p := by
  unfold meanEnthalpy firstMomentIntegral
  have hinner : ∀ V : ℝ,
      (∫ γ, F.microEnthalpy p V γ * F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) =
        (F.weightIntegral β p)⁻¹ *
          (F.innerM1 V β p * Real.exp (-(β * p * V))) := by
    intro V
    have hfun : (fun γ => F.microEnthalpy p V γ * F.nptDensity V₀ β p V γ) =
        fun γ => (F.weightIntegral β p)⁻¹ *
          ((F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) *
            Real.exp (-(β * p * V))) := by
      funext γ
      rw [nptDensity_eq F hV₀]
      ring
    rw [hfun, integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul]
  exact (div_eq_inv_mul _ _).symm

/-- The normalized second enthalpy moment equals `M₂(β, p) / Z(β, p)`. -/
theorem secondMomentEnthalpy_eq_div {V₀ : ℝ} (hV₀ : V₀ ≠ 0) (β p : ℝ) :
    F.secondMomentEnthalpy V₀ β p = F.secondMomentIntegral β p / F.weightIntegral β p := by
  unfold secondMomentEnthalpy secondMomentIntegral
  have hinner : ∀ V : ℝ,
      (∫ γ, (F.microEnthalpy p V γ) ^ 2 * F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) =
        (F.weightIntegral β p)⁻¹ *
          (F.innerM2 V β p * Real.exp (-(β * p * V))) := by
    intro V
    have hfun : (fun γ => (F.microEnthalpy p V γ) ^ 2 * F.nptDensity V₀ β p V γ) =
        fun γ => (F.weightIntegral β p)⁻¹ *
          (((F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ))) *
            Real.exp (-(β * p * V))) := by
      funext γ
      rw [nptDensity_eq F hV₀]
      ring
    rw [hfun, integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul]
  exact (div_eq_inv_mul _ _).symm

/-- The normalized NPT weight integrates to `1` over `(0, ∞) × Γ_N(V)` whenever
    the unnormalized volume integral is nonzero and integrable. -/
theorem integral_nptDensity_eq_one {V₀ : ℝ} (hV₀ : V₀ ≠ 0) {β p : ℝ}
    (hZ : F.weightIntegral β p ≠ 0)
    (_hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0)) :
    (∫ V in Set.Ioi 0, ∫ γ, F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) = 1 := by
  have hinner : ∀ V : ℝ,
      (∫ γ, F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) =
        (F.weightIntegral β p)⁻¹ * (F.canonicalZ V β * Real.exp (-(β * p * V))) := by
    intro V
    simp_rw [nptDensity_eq F hV₀]
    rw [integral_const_mul, integral_mul_const]
    rfl
  simp_rw [hinner]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hZ

/-- Expanding `innerM1` as the sum of the internal-energy moment and `p * V * Z_N`
    when the internal-energy Boltzmann factor and its energy moment are integrable
    on the fiber. -/
theorem innerM1_eq_add (V β p : ℝ)
    (hInt0 : Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hIntE : Integrable (fun γ => F.energy V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V)) :
    F.innerM1 V β p =
      (∫ γ, F.energy V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)) +
        p * V * F.canonicalZ V β := by
  unfold innerM1 canonicalZ
  have hfun : (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) =
      fun γ => F.energy V γ * Real.exp (-(β * F.energy V γ)) +
        (p * V) * Real.exp (-(β * F.energy V γ)) := by
    funext γ
    unfold microEnthalpy NPT.microEnthalpy
    ring
  rw [hfun, integral_add hIntE (hInt0.const_mul (p * V)), integral_const_mul]

/-- Non-negativity of the NPT enthalpy variance from convergence of the required
    integrals and finiteness of the first and second moments.

    由相关积分收敛及一阶、二阶矩有限证明 NPT 焓方差非负。 -/
theorem varEnthalpy_nonneg {V₀ β p : ℝ} (hV₀ : 0 < V₀)
    (hWpos : 0 < F.nptDelta V₀ β p)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V)) :
    0 ≤ F.varEnthalpy V₀ β p := by
  have hZ : 0 < F.weightIntegral β p := (nptDelta_pos_iff_weightIntegral_pos F hV₀ β p).mp hWpos
  let c : ℝ := F.meanEnthalpy V₀ β p
  have hc : c = F.meanEnthalpy V₀ β p := rfl
  have hc_div : c = F.firstMomentIntegral β p / F.weightIntegral β p :=
    meanEnthalpy_eq_div F (ne_of_gt hV₀) β p
  have hfiber : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      (∫ γ, (F.microEnthalpy p V γ - c) ^ 2 * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)) =
        (F.innerM2 V β p - 2 * c * F.innerM1 V β p) + c ^ 2 * F.canonicalZ V β := by
    filter_upwards [hInner0, hInner1, hInner2] with V h0 h1 h2
    exact integral_centered_sq_mul h0 h1 h2
  have houter : (∫ V in Set.Ioi 0,
      ((F.innerM2 V β p - 2 * c * F.innerM1 V β p) + c ^ 2 * F.canonicalZ V β) *
        Real.exp (-(β * p * V))) =
      (F.secondMomentIntegral β p - 2 * c * F.firstMomentIntegral β p) +
        c ^ 2 * F.weightIntegral β p := by
    have hfun : (fun V => ((F.innerM2 V β p - 2 * c * F.innerM1 V β p) + c ^ 2 * F.canonicalZ V β) *
        Real.exp (-(β * p * V))) =
      fun V => (F.innerM2 V β p * Real.exp (-(β * p * V)) -
        (2 * c) * (F.innerM1 V β p * Real.exp (-(β * p * V)))) +
        c ^ 2 * (F.canonicalZ V β * Real.exp (-(β * p * V))) := by
      funext V
      ring
    rw [hfun]
    rw [integral_add (by exact hInt2.sub (hInt1.const_mul (2 * c))) (hInt0.const_mul (c ^ 2)),
      integral_sub hInt2 (hInt1.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    rfl
  have hnonneg : 0 ≤ F.secondMomentIntegral β p - 2 * c * F.firstMomentIntegral β p +
      c ^ 2 * F.weightIntegral β p := by
    rw [← houter]
    apply integral_nonneg_of_ae
    filter_upwards [hfiber] with V hV
    rw [← hV]
    apply mul_nonneg _ (Real.exp_pos _).le
    apply integral_nonneg
    intro γ
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hvar : F.varEnthalpy V₀ β p =
      (F.secondMomentIntegral β p - 2 * c * F.firstMomentIntegral β p +
        c ^ 2 * F.weightIntegral β p) / F.weightIntegral β p := by
    unfold varEnthalpy
    rw [secondMomentEnthalpy_eq_div F (ne_of_gt hV₀), ← hc, hc_div]
    field_simp
    ring
  rw [hvar]
  exact div_nonneg hnonneg hZ.le

/-! ## Differentiation under the phase-space and volume integral signs -/

/-- Differentiation under the inner phase-space integral `dΓ` for `Z_N(V, β)`,
    from a local integrable bound on `|E_N(Γ)| * exp(-b * E_N(Γ))`. -/
theorem hasDerivAt_canonicalZ_of_dominated (V β _p : ℝ) {s : Set ℝ} {boundZ : F.Γ V → ℝ}
    (hs : s ∈ 𝓝 β)
    (hInt : Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable (fun γ => Real.exp (-(b * F.energy V γ)))
      (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable (fun γ => F.energy V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V))
    (hBound : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      |F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundZ γ)
    (hBoundInt : Integrable boundZ (F.phaseMeasure V)) :
    HasDerivAt (fun b => F.canonicalZ V b)
      (-∫ γ, F.energy V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V)) β := by
  let F' : ℝ → F.Γ V → ℝ := fun b γ => -(F.energy V γ * Real.exp (-(b * F.energy V γ)))
  have hF'meas : AEStronglyMeasurable (F' β) (F.phaseMeasure V) := hDerivMeas.neg
  have hbound' : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s, ‖F' b γ‖ ≤ boundZ γ := by
    filter_upwards [hBound] with γ hγ b hb
    simpa [F', Real.norm_eq_abs, abs_mul, Real.abs_exp] using hγ b hb
  have hdiff : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      HasDerivAt (fun b' => Real.exp (-(b' * F.energy V γ))) (F' b γ) b :=
    ae_of_all _ (fun γ b _ => hasDerivAt_boltzmann_exp (F.energy V γ) b)
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := F.phaseMeasure V) (F := fun b γ => Real.exp (-(b * F.energy V γ)))
    (F' := F') (bound := boundZ) hs hMeas hInt hF'meas hbound' hBoundInt hdiff
  have hint_eq : (∫ γ, F' β γ ∂(F.phaseMeasure V)) =
      -∫ γ, F.energy V γ * Real.exp (-(β * F.energy V γ)) ∂(F.phaseMeasure V) := by
    rw [show F' β = fun γ => -(F.energy V γ * Real.exp (-(β * F.energy V γ))) from rfl,
      integral_neg]
  rwa [hint_eq] at hder

/-- Differentiation under the outer volume integral for `weightIntegral` at fixed
    pressure `p`, given inner differentiability of `Z_N(V, b)` and an integrable
    outer dominator for the first-moment volume integrand. -/
theorem hasDerivAt_weightIntegral_of_dominated (β p : ℝ) {s : Set ℝ} {boundW : ℝ → ℝ}
    (hs : s ∈ 𝓝 β)
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun V => F.canonicalZ V b * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0)))
    (hInt : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInnerDeriv : ∀ V, ∀ b ∈ s, HasDerivAt (fun b' => F.canonicalZ V b')
      (-∫ γ, F.energy V γ * Real.exp (-(b * F.energy V γ)) ∂(F.phaseMeasure V)) b)
    (hInnerInt0 : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hInnerIntE : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => F.energy V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable
      (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (volume.restrict (Set.Ioi 0)))
    (hBound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      ‖-(F.innerM1 V b p * Real.exp (-(b * p * V)))‖ ≤ boundW V)
    (hBoundInt : IntegrableOn boundW (Set.Ioi 0)) :
    IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b => F.weightIntegral b p) (-F.firstMomentIntegral β p) β := by
  let F' : ℝ → ℝ → ℝ := fun b V => -(F.innerM1 V b p * Real.exp (-(b * p * V)))
  have hdiff : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      HasDerivAt (fun b' => F.canonicalZ V b' * Real.exp (-(b' * p * V))) (F' b V) b := by
    refine ae_of_all _ (fun V b hb => ?_)
    have hz := hInnerDeriv V b hb
    have hmul := hz.mul (hasDerivAt_volume_exp p V b)
    have hm1 := innerM1_eq_add F V b p (hInnerInt0 V b hb) (hInnerIntE V b hb)
    have hval : (-∫ γ, F.energy V γ * Real.exp (-(b * F.energy V γ)) ∂(F.phaseMeasure V)) *
        Real.exp (-(b * p * V)) +
        F.canonicalZ V b * (-(p * V * Real.exp (-(b * p * V)))) = F' b V := by
      rw [show F' b V = -(F.innerM1 V b p * Real.exp (-(b * p * V))) from rfl, hm1]
      ring
    rw [hval] at hmul
    exact hmul
  obtain ⟨hInt', hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0))
    (F := fun b V => F.canonicalZ V b * Real.exp (-(b * p * V)))
    (F' := F') (bound := boundW) hs hMeas hInt hDerivMeas.neg hBound hBoundInt hdiff
  have hint_eq : (∫ V in Set.Ioi 0, F' β V) = -F.firstMomentIntegral β p := by
    rw [show F' β = fun V => -(F.innerM1 V β p * Real.exp (-(β * p * V))) from rfl, integral_neg]
    rfl
  rw [hint_eq] at hder
  refine ⟨?_, hder⟩
  have hfun : -F' β = fun V => F.innerM1 V β p * Real.exp (-(β * p * V)) := by
    funext V
    simp [F']
  rw [← hfun]
  exact hInt'.neg

/-- Differentiation under the inner phase-space integral `dΓ` for `innerM1`. -/
theorem hasDerivAt_innerM1_of_dominated (V β p : ℝ) {s : Set ℝ} {boundM1 : F.Γ V → ℝ}
    (hs : s ∈ 𝓝 β)
    (hInt : Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V))
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable
      (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ)))
      (F.phaseMeasure V))
    (hBound : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      |F.microEnthalpy p V γ * F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundM1 γ)
    (hBoundInt : Integrable boundM1 (F.phaseMeasure V)) :
    HasDerivAt (fun b => F.innerM1 V b p)
      (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))
        ∂(F.phaseMeasure V)) β := by
  let F' : ℝ → F.Γ V → ℝ := fun b γ =>
    -(F.microEnthalpy p V γ * F.energy V γ * Real.exp (-(b * F.energy V γ)))
  have hF'meas : AEStronglyMeasurable (F' β) (F.phaseMeasure V) := by
    have hfun : F' β = fun γ => -(F.energy V γ * F.microEnthalpy p V γ *
        Real.exp (-(β * F.energy V γ))) := by
      funext γ
      unfold F'
      ring
    rw [hfun]
    exact hDerivMeas.neg
  have hbound' : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s, ‖F' b γ‖ ≤ boundM1 γ := by
    filter_upwards [hBound] with γ hγ b hb
    simpa [F', Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm] using hγ b hb
  have hdiff : ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
      HasDerivAt (fun b' => F.microEnthalpy p V γ * Real.exp (-(b' * F.energy V γ)))
        (F' b γ) b :=
    ae_of_all _ (fun γ b _ => hasDerivAt_moment_integrand (F.microEnthalpy p V γ) (F.energy V γ) b)
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := F.phaseMeasure V)
    (F := fun b γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
    (F' := F') (bound := boundM1) hs hMeas hInt hF'meas hbound' hBoundInt hdiff
  have hint_eq : (∫ γ, F' β γ ∂(F.phaseMeasure V)) =
      -∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))
        ∂(F.phaseMeasure V) := by
    rw [show F' β = fun γ => -(F.microEnthalpy p V γ * F.energy V γ *
      Real.exp (-(β * F.energy V γ))) from rfl, integral_neg]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun γ => by
      unfold microEnthalpy NPT.microEnthalpy
      ring)
  rwa [hint_eq] at hder

/-- Differentiation under the outer volume integral for `firstMomentIntegral` at
    fixed pressure `p`, giving `M₁' = -M₂`. -/
theorem hasDerivAt_firstMomentIntegral_of_dominated (β p : ℝ) {s : Set ℝ} {boundM1 : ℝ → ℝ}
    (hs : s ∈ 𝓝 β)
    (hMeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0)))
    (hInt : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInnerDeriv : ∀ V, ∀ b ∈ s, HasDerivAt (fun b' => F.innerM1 V b' p)
      (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) b)
    (_hInnerInt0 : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V))
    (hInnerIntM1 : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
        (F.phaseMeasure V))
    (hInnerIntHE : ∀ V, ∀ b ∈ s,
      Integrable (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
        (F.phaseMeasure V))
    (hDerivMeas : AEStronglyMeasurable
      (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (volume.restrict (Set.Ioi 0)))
    (hBound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      ‖-(F.innerM2 V b p * Real.exp (-(b * p * V)))‖ ≤ boundM1 V)
    (hBoundInt : IntegrableOn boundM1 (Set.Ioi 0)) :
    IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b => F.firstMomentIntegral b p) (-F.secondMomentIntegral β p) β := by
  let F' : ℝ → ℝ → ℝ := fun b V => -(F.innerM2 V b p * Real.exp (-(b * p * V)))
  have hdiff : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
      HasDerivAt (fun b' => F.innerM1 V b' p * Real.exp (-(b' * p * V))) (F' b V) b := by
    refine ae_of_all _ (fun V b hb => ?_)
    have hm1 := hInnerDeriv V b hb
    have hmul := hm1.mul (hasDerivAt_volume_exp p V b)
    have htarget : (∫ γ, (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) =
        (∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
          ∂(F.phaseMeasure V)) + p * V * F.innerM1 V b p := by
      unfold innerM1
      rw [← integral_const_mul, ← integral_add (hInnerIntHE V b hb) ((hInnerIntM1 V b hb).const_mul (p * V))]
      apply integral_congr_ae
      exact ae_of_all _ (fun γ => by
        unfold microEnthalpy NPT.microEnthalpy
        ring)
    have hval : (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) * Real.exp (-(b * p * V)) +
        F.innerM1 V b p * (-(p * V * Real.exp (-(b * p * V)))) = F' b V := by
      rw [show F' b V = -(F.innerM2 V b p * Real.exp (-(b * p * V))) from rfl]
      unfold innerM2
      rw [htarget]
      ring
    rw [hval] at hmul
    exact hmul
  obtain ⟨hInt', hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0))
    (F := fun b V => F.innerM1 V b p * Real.exp (-(b * p * V)))
    (F' := F') (bound := boundM1) hs hMeas hInt hDerivMeas.neg hBound hBoundInt hdiff
  have hint_eq : (∫ V in Set.Ioi 0, F' β V) = -F.secondMomentIntegral β p := by
    rw [show F' β = fun V => -(F.innerM2 V β p * Real.exp (-(β * p * V))) from rfl, integral_neg]
    rfl
  rw [hint_eq] at hder
  refine ⟨?_, hder⟩
  have hfun : -F' β = fun V => F.innerM2 V β p * Real.exp (-(β * p * V)) := by
    funext V
    simp [F']
  rw [← hfun]
  exact hInt'.neg

end FiberedNPT

end NPT
end


/- ---- Source file: Proofs/Main.lean ---- -/
section
/-!
# Main NPT Fluctuation–Response Theorems and Reference-Volume Invariance

This file proves the identities stated in Theory Card TH-000266:

1. `NPT.npt_mean_enthalpy_eq_neg_deriv_logDelta` — `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`.
2. `NPT.npt_var_enthalpy_eq_second_deriv_logDelta` — `Var(𝓗) = ∂²β ln Δ_N |ₚ`.
3. `NPT.npt_var_enthalpy_nonneg` — `Var(𝓗) ≥ 0` (and `∂²β ln Δ_N |ₚ ≥ 0`).
4. `NPT.npt_heatCapacityP_eq_var_div` — `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`.
5. `NPT.nptDelta_rescale_referenceVolume` and companions — changing the fixed
   reference volume `V₀` to `c * V₀` (`c > 0`) multiplies `Δ_N` by `c⁻¹` and
   leaves `⟨𝓗⟩`, `Var(𝓗)`, `∂β ln Δ_N`, `∂²β ln Δ_N`, and `C_p` unchanged.
6. `NPT.npt_main` — the bundled explicit-hypothesis main theorem.
7. `NPT.FiberedNPT.DominatedRegularity` and `DominatedRegularity.npt_main` —
   a bundled interface carrying explicit local domination bounds that discharge
   differentiation under the `dΓ` and `dV` integral signs, with the unpacking
   theorem `DominatedRegularity.npt_main`.

本文件证明理论卡 TH-000266 的恒等式：平均焓等于 `-∂β ln Δ_N`、焓方差等于 `∂²β ln Δ_N`
且非负、定压热容 `C_p = Var(𝓗)/(kB*T²)`，以及改变固定参考体积 `V₀` 仅将 `Δ_N` 乘以常数
而不改变上述响应量；并给出显式假设主定理 `NPT.npt_main` 与携带局部控制条件的
`DominatedRegularity` 接口及其解包定理。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

variable (F : FiberedNPT)

/-! ## First and second enthalpy response identities -/

/-- Mean microscopic enthalpy as minus the isobaric `β`-derivative of `ln Δ_N`:
    `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`.

    平均微观焓等于 `-∂β ln Δ_N |ₚ`。 -/
theorem npt_mean_enthalpy_eq_neg_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β := by
  have hW : ∀ b ∈ s, F.weightIntegral b p ≠ 0 := fun b hb =>
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ b p).mp (hWpos b hb))
  have hlogW := hasDerivAt_log_partition hs hso hW h1
  have hV₀' : V₀⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hV₀)
  have heq : (fun b => Real.log (F.nptDelta V₀ b p)) =ᶠ[𝓝 β]
      fun b => Real.log V₀⁻¹ + Real.log (F.weightIntegral b p) := by
    filter_upwards [hs] with b hb
    unfold FiberedNPT.nptDelta
    exact Real.log_mul hV₀' (hW b hb)
  have hlogΔ : HasDerivAt (fun b => Real.log (F.nptDelta V₀ b p))
      (-(F.firstMomentIntegral β p / F.weightIntegral β p)) β := by
    have hadd := hlogW.add_const (Real.log V₀⁻¹)
    exact hadd.congr_of_eventuallyEq (by
      filter_upwards [heq] with b hb
      rw [hb, add_comm])
  rw [hlogΔ.deriv, FiberedNPT.meanEnthalpy_eq_div F (ne_of_gt hV₀)]
  ring

/-- Enthalpy variance as the second isobaric `β`-derivative of `ln Δ_N`:
    `Var(𝓗) = ∂²β ln Δ_N |ₚ`.

    焓方差等于 `∂²β ln Δ_N |ₚ`。 -/
theorem npt_var_enthalpy_eq_second_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β := by
  have hW : ∀ b ∈ s, F.weightIntegral b p ≠ 0 := fun b hb =>
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ b p).mp (hWpos b hb))
  have hsecond := hasDerivAt_deriv_log_partition (M2 := fun b => F.secondMomentIntegral b p) hs hso hW h1 h2
  have hV₀' : V₀⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hV₀)
  have hderiv_eq : deriv (fun b => Real.log (F.nptDelta V₀ b p)) =ᶠ[𝓝 β]
      deriv (fun b => Real.log (F.weightIntegral b p)) := by
    filter_upwards [hs] with b hb
    have hs_b : s ∈ 𝓝 b := hso.mem_nhds hb
    have hlogW := (h1 b hb).log (hW b hb)
    have heq : (fun b' => Real.log (F.nptDelta V₀ b' p)) =ᶠ[𝓝 b]
        fun b' => Real.log V₀⁻¹ + Real.log (F.weightIntegral b' p) := by
      filter_upwards [hs_b] with b' hb'
      unfold FiberedNPT.nptDelta
      exact Real.log_mul hV₀' (hW b' hb')
    have hadd : HasDerivAt (fun b' => Real.log (F.nptDelta V₀ b' p))
        (-F.firstMomentIntegral b p / F.weightIntegral b p) b :=
      (hlogW.add_const (Real.log V₀⁻¹)).congr_of_eventuallyEq (by
        filter_upwards [heq] with b' hb'
        rw [hb', add_comm])
    rw [hadd.deriv, hlogW.deriv]
  have hvar_eq : F.varEnthalpy V₀ β p =
      F.secondMomentIntegral β p / F.weightIntegral β p -
        (F.firstMomentIntegral β p / F.weightIntegral β p) ^ 2 := by
    unfold FiberedNPT.varEnthalpy
    rw [F.secondMomentEnthalpy_eq_div (ne_of_gt hV₀), F.meanEnthalpy_eq_div (ne_of_gt hV₀)]
  have hcongr := hsecond.congr_of_eventuallyEq hderiv_eq
  rw [hvar_eq]
  exact hcongr.deriv.symm

/-- Mean enthalpy satisfies `∂β ⟨𝓗⟩ = -Var(𝓗)` at fixed `p`. -/
theorem npt_hasDerivAt_meanEnthalpy_beta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    HasDerivAt (fun b => F.meanEnthalpy V₀ b p) (-F.varEnthalpy V₀ β p) β := by
  have hW : ∀ b ∈ s, F.weightIntegral b p ≠ 0 := fun b hb =>
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ b p).mp (hWpos b hb))
  have hmean := hasDerivAt_meanH_of_boltzmann (M2 := fun b => F.secondMomentIntegral b p) hs hso hW h1 h2
  have hvar_eq : F.varEnthalpy V₀ β p =
      F.secondMomentIntegral β p / F.weightIntegral β p -
        (F.firstMomentIntegral β p / F.weightIntegral β p) ^ 2 := by
    unfold FiberedNPT.varEnthalpy
    rw [F.secondMomentEnthalpy_eq_div (ne_of_gt hV₀), F.meanEnthalpy_eq_div (ne_of_gt hV₀)]
  rw [hvar_eq]
  have hfun : (fun b => F.meanEnthalpy V₀ b p) =
      fun b => F.firstMomentIntegral b p / F.weightIntegral b p := by
    funext b
    exact F.meanEnthalpy_eq_div (ne_of_gt hV₀) b p
  rw [hfun]
  exact hmean

/-- Constant-pressure heat capacity equals `Var(𝓗) / (kB * T²)`:
    `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗) / (kB * T²)`.

    定压热容等于 `Var(𝓗) / (kB * T²)`。 -/
theorem npt_heatCapacityP_eq_var_div {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) := by
  have hmean := npt_hasDerivAt_meanEnthalpy_beta F hV₀ hs hso hWpos h1 h2
  have hcp := hasDerivAt_heatCapacity_of_mean hmean hβ hkB hT
  exact hcp.deriv

/-- Non-negativity of enthalpy variance and of `∂²β ln Δ_N |ₚ` under convergence
    of the required integrals and finite first and second moments.

    在相关积分收敛、一阶与二阶矩有限时，焓方差与 `∂²β ln Δ_N |ₚ` 均非负。 -/
theorem npt_var_enthalpy_nonneg {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V)) :
    0 ≤ F.varEnthalpy V₀ β p ∧
      0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β := by
  have hvar := F.varEnthalpy_nonneg hV₀ (hWpos β (mem_of_mem_nhds hs)) hInt0 hInt1 hInt2
    hInner0 hInner1 hInner2
  refine ⟨hvar, ?_⟩
  rw [← npt_var_enthalpy_eq_second_deriv_logDelta F hV₀ hs hso hWpos h1 h2]
  exact hvar

/-! ## Invariance under changing the fixed reference volume `V₀` -/

/-- Changing the fixed reference volume `V₀` to `c * V₀` multiplies `Δ_N(β, p)`
    by `c⁻¹`: `Δ_N^{(c V₀)}(β, p) = c⁻¹ * Δ_N^{(V₀)}(β, p)`.

    将固定参考体积 `V₀` 改为 `c * V₀` 会把 `Δ_N(β, p)` 乘以 `c⁻¹`。 -/
theorem nptDelta_rescale_referenceVolume (V₀ c β p : ℝ) :
    F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p := by
  unfold FiberedNPT.nptDelta
  rw [mul_inv, mul_assoc]

/-- For `c > 0`, `ln Δ_N` shifts by the additive constant `ln c⁻¹` wherever
    `Δ_N ≠ 0`. -/
theorem npt_logDelta_rescale_referenceVolume {V₀ c β p : ℝ} (hc : 0 < c)
    (hΔ : F.nptDelta V₀ β p ≠ 0) :
    F.logDelta (c * V₀) p β = Real.log c⁻¹ + F.logDelta V₀ p β := by
  unfold FiberedNPT.logDelta
  rw [nptDelta_rescale_referenceVolume, Real.log_mul (inv_ne_zero (ne_of_gt hc)) hΔ]

/-- Changing `V₀` to `c * V₀` (`c ≠ 0`) leaves the mean enthalpy `⟨𝓗⟩` unchanged. -/
theorem npt_meanEnthalpy_rescale_referenceVolume {V₀ c β p : ℝ} (hV₀ : V₀ ≠ 0)
    (hc : c ≠ 0) :
    F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p := by
  rw [F.meanEnthalpy_eq_div (mul_ne_zero hc hV₀), F.meanEnthalpy_eq_div hV₀]

/-- Changing `V₀` to `c * V₀` (`c ≠ 0`) leaves the enthalpy variance `Var(𝓗)`
    unchanged. -/
theorem npt_varEnthalpy_rescale_referenceVolume {V₀ c β p : ℝ} (hV₀ : V₀ ≠ 0)
    (hc : c ≠ 0) :
    F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p := by
  unfold FiberedNPT.varEnthalpy
  rw [F.secondMomentEnthalpy_eq_div (mul_ne_zero hc hV₀),
    F.secondMomentEnthalpy_eq_div hV₀,
    npt_meanEnthalpy_rescale_referenceVolume F hV₀ hc]

/-- Changing `V₀` to `c * V₀` (`c ≠ 0`) leaves the constant-pressure heat
    capacity `C_p` unchanged. -/
theorem npt_heatCapacityP_rescale_referenceVolume {V₀ c kB p T : ℝ} (hV₀ : V₀ ≠ 0)
    (hc : c ≠ 0) :
    F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T := by
  unfold FiberedNPT.heatCapacityP
  congr 1
  funext T'
  exact npt_meanEnthalpy_rescale_referenceVolume F hV₀ hc

/-- For `c > 0`, `∂β ln Δ_N` is unchanged on any neighborhood where `Δ_N ≠ 0`. -/
theorem npt_deriv_logDelta_rescale_referenceVolume {V₀ c β p : ℝ} {s : Set ℝ}
    (hc : 0 < c) (hs : s ∈ 𝓝 β) (_hso : IsOpen s)
    (hW : ∀ b ∈ s, F.nptDelta V₀ b p ≠ 0) :
    deriv (fun b => F.logDelta (c * V₀) p b) β = deriv (fun b => F.logDelta V₀ p b) β := by
  have hEq : (fun b => F.logDelta (c * V₀) p b) =ᶠ[𝓝 β]
      fun b => Real.log c⁻¹ + F.logDelta V₀ p b := by
    filter_upwards [hs] with b hb
    exact npt_logDelta_rescale_referenceVolume F hc (hW b hb)
  rw [hEq.deriv_eq]
  simpa only [add_comm] using
    congrFun (deriv_add_const' (f := fun b => F.logDelta V₀ p b) (Real.log c⁻¹)) β

/-- For `c > 0`, `∂²β ln Δ_N` is unchanged on any open neighborhood where
    `Δ_N ≠ 0`. -/
theorem npt_second_deriv_logDelta_rescale_referenceVolume {V₀ c β p : ℝ} {s : Set ℝ}
    (hc : 0 < c) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hW : ∀ b ∈ s, F.nptDelta V₀ b p ≠ 0) :
    deriv (fun b => deriv (fun b' => F.logDelta (c * V₀) p b') b) β =
      deriv (fun b => deriv (fun b' => F.logDelta V₀ p b') b) β := by
  have hEq : deriv (fun b => F.logDelta (c * V₀) p b) =ᶠ[𝓝 β]
      deriv (fun b => F.logDelta V₀ p b) := by
    filter_upwards [hs] with b hb
    exact npt_deriv_logDelta_rescale_referenceVolume F hc (hso.mem_nhds hb) hso hW
  exact hEq.deriv_eq

/-! ## Bundled main theorems -/

/-- **Main theorem (explicit hypotheses).**
    Under the Theory Card's assumptions — fixed `N` and `p`, positive reference
    volume `V₀`, convergence of the required integrals, finite first and second
    moments, and differentiability under the integral sign on an open
    neighborhood of `β = 1/(kB*T)` — the NPT enthalpy fluctuation–response
    identities hold, `Var(𝓗) ≥ 0`, `C_p = Var(𝓗)/(kB*T²)`, and changing `V₀`
    to any `c * V₀` (`c > 0`) leaves `⟨𝓗⟩` and `Var(𝓗)` invariant.

    **主定理（显式假设）。** 在理论卡假设下（固定 `N,p`，参考体积 `V₀ > 0`，相关积分收敛，
    一阶与二阶矩有限，且在 `β = 1/(kB*T)` 的某开邻域内可在积分号下求导），NPT 焓涨落–响应
    恒等式成立，`Var(𝓗) ≥ 0`，`C_p = Var(𝓗)/(kB*T²)`，且将 `V₀` 改为任意 `c * V₀`（`c > 0`）
    保持 `⟨𝓗⟩` 与 `Var(𝓗)` 不变。 -/
theorem npt_main {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V)) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    0 ≤ F.varEnthalpy V₀ β p ∧
    0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
    ∀ c : ℝ, 0 < c →
      F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
      F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
      F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T := by
  refine ⟨npt_mean_enthalpy_eq_neg_deriv_logDelta F hV₀ hs hso hWpos h1,
    npt_var_enthalpy_eq_second_deriv_logDelta F hV₀ hs hso hWpos h1 h2, ?_⟩
  obtain ⟨hv, hdv⟩ := npt_var_enthalpy_nonneg F hV₀ hs hso hWpos h1 h2 hInt0 hInt1 hInt2
    hInner0 hInner1 hInner2
  refine ⟨hv, hdv, npt_heatCapacityP_eq_var_div F hV₀ hkB hT hβ hs hso hWpos h1 h2, ?_⟩
  intro c hc
  exact ⟨nptDelta_rescale_referenceVolume F V₀ c β p,
    npt_meanEnthalpy_rescale_referenceVolume F (ne_of_gt hV₀) (ne_of_gt hc),
    npt_varEnthalpy_rescale_referenceVolume F (ne_of_gt hV₀) (ne_of_gt hc),
    npt_heatCapacityP_rescale_referenceVolume F (ne_of_gt hV₀) (ne_of_gt hc)⟩

namespace FiberedNPT

/-- Bundled local domination and regularity conditions on an open neighborhood
    `s` of `β` at fixed pressure `p` and reference volume `V₀`.

    These are explicit sufficient conditions discharging convergence, finite
    moments, and differentiation under both the phase-space (`dΓ`) and volume
    (`dV`) integral signs on `s`. All fields are ordinary projections; see
    `DominatedRegularity.npt_main` for the unpacking theorem.

    在开邻域 `s` 上、固定压力 `p` 与参考体积 `V₀` 的局部控制与正则性条件打包结构。
    这些字段给出 `s` 上积分收敛、矩有限以及 `dΓ` 与 `dV` 积分号下求导的充分条件；
    所有字段均为普通投影，解包定理见 `DominatedRegularity.npt_main`。 -/
structure DominatedRegularity (F : FiberedNPT) (V₀ β p : ℝ) (s : Set ℝ) where
  /-- Reference volume is positive. -/
  V₀_pos : 0 < V₀
  /-- `s` is a neighborhood of `β`. -/
  mem_nhds : s ∈ 𝓝 β
  /-- `s` is open. -/
  isOpen : IsOpen s
  /-- `Δ_N(b, p) > 0` throughout `s`. -/
  delta_pos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p
  /-- Inner Boltzmann factor integrable on `s` for every `V`. -/
  innerZ_int : ∀ b ∈ s, ∀ V, Integrable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner Boltzmann factor measurable on `s` for every `V`. -/
  innerZ_meas : ∀ b ∈ s, ∀ V,
    AEStronglyMeasurable (fun γ => Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner energy-moment integrand integrable on `s` for every `V`. -/
  innerE_int : ∀ b ∈ s, ∀ V,
    Integrable (fun γ => F.energy V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner energy-moment integrand measurable on `s` for every `V`. -/
  innerE_meas : ∀ b ∈ s, ∀ V,
    AEStronglyMeasurable (fun γ => F.energy V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner dominator for `Z_N(V, b)`. -/
  boundZ : ∀ V, F.Γ V → ℝ
  /-- Inner domination bound for `Z_N(V, b)` on `s`. -/
  innerZ_bound : ∀ V, ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
    |F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundZ V γ
  /-- Inner dominator integrable for every `V`. -/
  boundZ_int : ∀ V, Integrable (boundZ V) (F.phaseMeasure V)
  /-- Inner first-moment integrand integrable on `s` for every `V`. -/
  innerM1_int : ∀ b ∈ s, ∀ V, Integrable
    (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner first-moment integrand measurable on `s` for every `V`. -/
  innerM1_meas : ∀ b ∈ s, ∀ V, AEStronglyMeasurable
    (fun γ => F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner `H * E` moment integrand integrable on `s` for every `V`. -/
  innerHE_int : ∀ b ∈ s, ∀ V, Integrable
    (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))) (F.phaseMeasure V)
  /-- Inner `H * E` moment integrand measurable on `s` for every `V`. -/
  innerHE_meas : ∀ b ∈ s, ∀ V, AEStronglyMeasurable
    (fun γ => F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ)))
    (F.phaseMeasure V)
  /-- Inner dominator for `innerM1`. -/
  boundInnerM1 : ∀ V, F.Γ V → ℝ
  /-- Inner domination bound for `innerM1` on `s`. -/
  innerM1_bound : ∀ V, ∀ᵐ γ ∂(F.phaseMeasure V), ∀ b ∈ s,
    |F.microEnthalpy p V γ * F.energy V γ| * Real.exp (-(b * F.energy V γ)) ≤ boundInnerM1 V γ
  /-- Inner `innerM1` dominator integrable for every `V`. -/
  boundInnerM1_int : ∀ V, Integrable (boundInnerM1 V) (F.phaseMeasure V)
  /-- Outer volume integrand for `Z` measurable on `s`. -/
  outerW_meas : ∀ b ∈ s, AEStronglyMeasurable
    (fun V => F.canonicalZ V b * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0))
  /-- Outer volume integrand for `Z` integrable on `s`. -/
  outerW_int : ∀ b ∈ s, IntegrableOn (fun V => F.canonicalZ V b * Real.exp (-(b * p * V))) (Set.Ioi 0)
  /-- Outer dominator for `weightIntegral`. -/
  boundW : ℝ → ℝ
  /-- Outer domination bound for `weightIntegral` on `s`. -/
  outerW_bound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
    ‖-(F.innerM1 V b p * Real.exp (-(b * p * V)))‖ ≤ boundW V
  /-- Outer dominator integrable on `Ioi 0`. -/
  boundW_int : IntegrableOn boundW (Set.Ioi 0)
  /-- Outer volume integrand for `M₁` measurable on `s`. -/
  outerM1_meas : ∀ b ∈ s, AEStronglyMeasurable
    (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0))
  /-- Outer volume integrand for `M₁` integrable on `s`. -/
  outerM1_int : ∀ b ∈ s, IntegrableOn (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0)
  /-- Outer dominator for `firstMomentIntegral`. -/
  boundOuterM1 : ℝ → ℝ
  /-- Outer domination bound for `firstMomentIntegral` on `s`. -/
  outerM1_bound : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), ∀ b ∈ s,
    ‖-(F.innerM2 V b p * Real.exp (-(b * p * V)))‖ ≤ boundOuterM1 V
  /-- Outer `M₁` dominator integrable on `Ioi 0`. -/
  boundOuterM1_int : IntegrableOn boundOuterM1 (Set.Ioi 0)
  /-- Outer volume integrand for `M₂` measurable on `s`. -/
  outerM2_meas : ∀ b ∈ s, AEStronglyMeasurable
    (fun V => F.innerM2 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0))
  /-- Outer volume integrand for `M₂` integrable on `s`. -/
  outerM2_int : ∀ b ∈ s, IntegrableOn (fun V => F.innerM2 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0)
  /-- Inner second-moment fiber integrand integrable at `β` for a.e. `V`. -/
  innerM2_int : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)), Integrable
    (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V)

namespace DominatedRegularity

variable {V₀ β p : ℝ} {s : Set ℝ}

/-- Inner `Z_N(V, b)` is differentiable on `s` (unpacking the `dΓ` domination). -/
theorem hasDerivAt_canonicalZ (R : DominatedRegularity F V₀ β p s) (V : ℝ) (b : ℝ) (hb : b ∈ s) :
    HasDerivAt (fun b' => F.canonicalZ V b')
      (-∫ γ, F.energy V γ * Real.exp (-(b * F.energy V γ)) ∂(F.phaseMeasure V)) b := by
  have hs_b : s ∈ 𝓝 b := R.isOpen.mem_nhds hb
  have hmeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable (fun γ => Real.exp (-(b' * F.energy V γ)))
      (F.phaseMeasure V) := by
    filter_upwards [hs_b] with b' hb'
    exact R.innerZ_meas b' hb' V
  exact F.hasDerivAt_canonicalZ_of_dominated V b p hs_b (R.innerZ_int b hb V) hmeas
    (R.innerE_meas b hb V) (R.innerZ_bound V) (R.boundZ_int V)

/-- Outer `weightIntegral` is differentiable at every `b ∈ s` with derivative
    `-M₁(b, p)` (unpacking the `dV` domination). -/
theorem hasDerivAt_weightIntegral (R : DominatedRegularity F V₀ β p s) (b : ℝ) (hb : b ∈ s) :
    HasDerivAt (fun b' => F.weightIntegral b' p) (-F.firstMomentIntegral b p) b := by
  have hs_b : s ∈ 𝓝 b := R.isOpen.mem_nhds hb
  have hmeasW : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun V => F.canonicalZ V b' * Real.exp (-(b' * p * V))) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs_b] with b' hb'
    exact R.outerW_meas b' hb'
  exact (F.hasDerivAt_weightIntegral_of_dominated b p hs_b hmeasW (R.outerW_int b hb)
    (fun V b' hb' => R.hasDerivAt_canonicalZ F V b' hb')
    (fun V b' hb' => R.innerZ_int b' hb' V)
    (fun V b' hb' => R.innerE_int b' hb' V) (R.outerM1_meas b hb) R.outerW_bound R.boundW_int).2

/-- Inner `innerM1` is differentiable on `s`. -/
theorem hasDerivAt_innerM1 (R : DominatedRegularity F V₀ β p s) (V : ℝ) (b : ℝ) (hb : b ∈ s) :
    HasDerivAt (fun b' => F.innerM1 V b' p)
      (-∫ γ, F.energy V γ * F.microEnthalpy p V γ * Real.exp (-(b * F.energy V γ))
        ∂(F.phaseMeasure V)) b := by
  have hs_b : s ∈ 𝓝 b := R.isOpen.mem_nhds hb
  have hmeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun γ => F.microEnthalpy p V γ * Real.exp (-(b' * F.energy V γ))) (F.phaseMeasure V) := by
    filter_upwards [hs_b] with b' hb'
    exact R.innerM1_meas b' hb' V
  exact F.hasDerivAt_innerM1_of_dominated V b p hs_b (R.innerM1_int b hb V) hmeas
    (R.innerHE_meas b hb V) (R.innerM1_bound V) (R.boundInnerM1_int V)

/-- Outer `firstMomentIntegral` is differentiable at `β` with derivative `-M₂(β, p)`. -/
theorem hasDerivAt_firstMomentIntegral (R : DominatedRegularity F V₀ β p s) :
    HasDerivAt (fun b => F.firstMomentIntegral b p) (-F.secondMomentIntegral β p) β := by
  have hmeasM1 : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable
      (fun V => F.innerM1 V b p * Real.exp (-(b * p * V))) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [R.mem_nhds] with b hb
    exact R.outerM1_meas b hb
  exact (F.hasDerivAt_firstMomentIntegral_of_dominated β p R.mem_nhds hmeasM1
    (R.outerM1_int β (mem_of_mem_nhds R.mem_nhds)) R.hasDerivAt_innerM1
    (fun V b hb => R.innerZ_int b hb V)
    (fun V b hb => R.innerM1_int b hb V) (fun V b hb => R.innerHE_int b hb V)
    (R.outerM2_meas β (mem_of_mem_nhds R.mem_nhds))
    R.outerM1_bound R.boundOuterM1_int).2

/-- **Unpacking theorem for `DominatedRegularity`.**
    All conclusions of `NPT.npt_main` follow from the explicit domination fields
    of `R` and `β = 1/(kB*T)`.

    **`DominatedRegularity` 解包定理。** 由 `R` 的显式控制条件与 `β = 1/(kB*T)` 推出
    `NPT.npt_main` 的全部结论。 -/
theorem npt_main (R : DominatedRegularity F V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = inverseTemperature kB T) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    0 ≤ F.varEnthalpy V₀ β p ∧
    0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
    ∀ c : ℝ, 0 < c →
      F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
      F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
      F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T := by
  have hβs : β ∈ s := mem_of_mem_nhds R.mem_nhds
  exact NPT.npt_main F R.V₀_pos hkB hT hβ R.mem_nhds R.isOpen R.delta_pos
    R.hasDerivAt_weightIntegral R.hasDerivAt_firstMomentIntegral
    (R.outerW_int β hβs) (R.outerM1_int β hβs) (R.outerM2_int β hβs)
    (ae_of_all _ (R.innerZ_int β hβs)) (ae_of_all _ (R.innerM1_int β hβs)) R.innerM2_int

end DominatedRegularity

end FiberedNPT

end NPT
end


/- ---- Source file: Proofs/Witness.lean ---- -/
section
/-!
# Concrete Non-Vacuity Witness: The One-Dimensional Classical Ideal Gas

We instantiate `FiberedNPT` with a single classical particle (`N = 1`) of mass
`m > 0` in a one-dimensional box `[0, V]` with momentum `u ∈ ℝ`, phase-space
measure `dΓ = dq du / h` (`h > 0`), and internal energy `E_1(q, u) = u² / (2m)`.

We prove:

* `idealGas1D_canonicalZ` — `Z_1(V, β) = (V / h) * √(2πm / β)` for `V, β > 0`,
  obtained by Fubini and the Gaussian integral.
* `idealGas1D_weightIntegral` and `idealGas1D_nptDelta` — exact evaluation of
  `Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)` via Euler's Gamma integral.
* `idealGas1D_dominatedRegularity` — all local domination, integrability, and
  measurability conditions of `DominatedRegularity` hold on `s = (β/2, ∞)`,
  so differentiation under both integral signs is genuinely satisfied.
* `idealGas1D_meanEnthalpy_eq`, `idealGas1D_varEnthalpy_eq`,
  `idealGas1D_varEnthalpy_pos`, `idealGas1D_heatCapacityP_eq`,
  `idealGas1D_heatCapacityP_pos` — exact fluctuation–response values at
  `β = 1/(kB*T)`:
  `⟨𝓗⟩ = (5/2) * kB * T`, `Var(𝓗) = (5/2) * (kB * T)² > 0`, and `C_p = (5/2) * kB > 0`.

本文件以单粒子（`N = 1`）一维经典理想气体实例化 `FiberedNPT`：构型空间为 `[0, V] × ℝ`，
相空间测度为 `dΓ = dq du / h`（`h > 0`），内能为 `E_1(q, u) = u² / (2m)`。
通过 Fubini 与 Gaussian 积分证明 `Z_1(V, β) = (V / h) * √(2πm / β)`，通过 Gamma 积分证明
`Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)`；并在 `s = (β/2, ∞)` 上验证全部局部控制、
可积性与可测性条件，从而真正满足积分号下求导假设。最终得到精确涨落–响应值：
`⟨𝓗⟩ = (5/2) * kB * T`，`Var(𝓗) = (5/2) * (kB * T)² > 0`，`C_p = (5/2) * kB > 0`。
-/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Topology

namespace NPT

/-! ## Elementary integrability on `(0, ∞)` -/

/-- For `a > 0` and any `n : ℕ`, `V ↦ V^n * exp(-(a * V))` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_pow_mul_exp {n : ℕ} {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun V : ℝ => V ^ n * Real.exp (-(a * V))) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => (t / a) ^ n * Real.exp (-t)) (Set.Ioi 0) := by
    have h := (Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)).const_mul
      ((1 / a) ^ n)
    have heq : (fun t : ℝ => (1 / a) ^ n * (Real.exp (-t) * t ^ (((n : ℝ) + 1) - 1))) =
        fun t => (t / a) ^ n * Real.exp (-t) := by
      funext t
      rw [add_sub_cancel_right, Real.rpow_natCast]
      ring
    rwa [heq] at h
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t / a) ^ n * Real.exp (-t)) 0 ha).mpr
    (by simpa using hg)
  have heq : (fun x : ℝ => ((a * x) / a) ^ n * Real.exp (-(a * x))) =
      fun x => x ^ n * Real.exp (-(a * x)) := by
    funext x
    rw [mul_div_cancel_left₀ x (ne_of_gt ha)]
  rwa [heq] at h

/-! ## The one-dimensional classical ideal gas model -/

/-- One-dimensional classical ideal gas (`N = 1`) with particle mass `m` and
    phase-space cell size `h`: configuration space `ℝ × ℝ` (position in `[0, V]`,
    momentum in `ℝ`), normalized phase-space measure `dq du / h`, and kinetic
    internal energy `u² / (2m)`.

    单粒子（`N = 1`）一维经典理想气体：质量 `m`，相空间格元尺度 `h`；
    构型空间 `ℝ × ℝ`（位置在 `[0, V]`，动量在 `ℝ`），归一化相空间测度 `dq du / h`，
    内能为动能 `u² / (2m)`。 -/
abbrev idealGas1D (m h : ℝ) : FiberedNPT where
  Γ := fun _ => ℝ × ℝ
  mspace := fun _ => inferInstance
  phaseMeasure := fun V => ENNReal.ofReal h⁻¹ • ((volume.restrict (Set.Icc 0 V)).prod volume)
  energy := fun _ x => x.2 ^ 2 / (2 * m)

@[simp] theorem idealGas1D_energy (m h V : ℝ) (x : ℝ × ℝ) :
    (idealGas1D m h).energy V x = x.2 ^ 2 / (2 * m) := rfl

@[simp] theorem idealGas1D_phaseMeasure (m h V : ℝ) :
    (idealGas1D m h).phaseMeasure V =
      ENNReal.ofReal h⁻¹ • ((volume.restrict (Set.Icc 0 V)).prod volume) := rfl

@[simp] theorem idealGas1D_microEnthalpy (m h V p : ℝ) (x : ℝ × ℝ) :
    (idealGas1D m h).microEnthalpy p V x = x.2 ^ 2 / (2 * m) + p * V := by
  unfold FiberedNPT.microEnthalpy NPT.microEnthalpy
  rw [idealGas1D_energy]

/-- For `V ≤ 0`, the box `[0, V]` has zero Lebesgue measure, so `phaseMeasure V = 0`. -/
theorem idealGas1D_phaseMeasure_eq_zero_of_nonpos {m h V : ℝ} (hV : V ≤ 0) :
    (idealGas1D m h).phaseMeasure V = 0 := by
  rw [idealGas1D_phaseMeasure]
  have hIcc : volume (Set.Icc 0 V) = 0 := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_eq_zero.mpr (by linarith)
  have hres : volume.restrict (Set.Icc 0 V) = 0 := Measure.restrict_eq_zero.mpr hIcc
  rw [hres, Measure.zero_prod, smul_zero]
/-- Canonical partition function of the 1D ideal gas from Fubini and the
    Gaussian integral: `Z_1(V, β) = (V / h) * √(2πm / β)`.

    由 Fubini 与 Gaussian 积分得到一维理想气体正则配分函数 `Z_1(V, β) = (V / h) * √(2πm / β)`。 -/
theorem idealGas1D_canonicalZ {m h V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (hm : 0 < m)
    (hh : 0 < h) :
    (idealGas1D m h).canonicalZ V β = (V / h) * Real.sqrt (2 * Real.pi * m / β) := by
  unfold FiberedNPT.canonicalZ
  rw [idealGas1D_phaseMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hh).le]
  have hfun : (fun x : ℝ × ℝ => Real.exp (-(β * (x.2 ^ 2 / (2 * m))))) =
      fun x : ℝ × ℝ => (fun _ : ℝ => (1 : ℝ)) x.1 *
        (fun u : ℝ => Real.exp (-(β / (2 * m)) * u ^ 2)) x.2 := by
    funext x
    simp only [one_mul]
    congr 1
    ring
  have hgauss : (∫ u : ℝ, Real.exp (-(β / (2 * m)) * u ^ 2)) =
      Real.sqrt (2 * Real.pi * m / β) := by
    rw [integral_gaussian]
    congr 1
    field_simp
  rw [hfun, integral_prod_mul (μ := volume.restrict (Set.Icc 0 V)) (ν := volume)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => Real.exp (-(β / (2 * m)) * u ^ 2))]
  rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hV.le]
  simp only [smul_eq_mul, mul_one, hgauss]
  ring

/-- Exact unnormalized NPT volume integral of the 1D ideal gas via the Euler
    Gamma integral `∫₀^∞ V e^(-(β p) V) dV = (β p)⁻²`.

    由 Euler Gamma 积分 `∫₀^∞ V e^(-(β p) V) dV = (β p)⁻²` 得到一维理想气体的未归一化体积积分。 -/
theorem idealGas1D_weightIntegral {m h β p : ℝ} (hβ : 0 < β) (hm : 0 < m) (hh : 0 < h)
    (hp : 0 < p) :
    (idealGas1D m h).weightIntegral β p =
      (Real.sqrt (2 * Real.pi * m) / h) * (β ^ (-(5 : ℝ) / 2) / p ^ 2) := by
  unfold FiberedNPT.weightIntegral
  have hcongr : (∫ V in Set.Ioi 0,
      (idealGas1D m h).canonicalZ V β * Real.exp (-(β * p * V))) =
      ∫ V in Set.Ioi 0,
        (Real.sqrt (2 * Real.pi * m / β) / h) * (V ^ ((2 : ℝ) - 1) * Real.exp (-((β * p) * V))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro V hV
    dsimp only
    rw [idealGas1D_canonicalZ hV hβ hm hh]
    have h1 : V ^ ((2 : ℝ) - 1) = V := by norm_num
    rw [h1]
    ring
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2)
    (mul_pos hβ hp)]
  have hG : Real.Gamma 2 = 1 := by
    simp
  rw [hG, mul_one]
  have hsq : Real.sqrt (2 * Real.pi * m / β) = Real.sqrt (2 * Real.pi * m) * β ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hβ.le]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ.le, one_div, div_eq_mul_inv]
  rw [hsq]
  have hrpow : β ^ (-(1 : ℝ) / 2) * ((1 / (β * p)) ^ (2 : ℝ)) = β ^ (-(5 : ℝ) / 2) / p ^ 2 := by
    have hinv : ((1 / (β * p)) ^ (2 : ℝ)) = (β * p) ^ (-(2 : ℝ)) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    rw [hinv, Real.mul_rpow hβ.le hp.le, ← mul_assoc, ← Real.rpow_add hβ]
    rw [show (-(1 : ℝ) / 2) + -(2 : ℝ) = -(5 : ℝ) / 2 by ring]
    rw [Real.rpow_neg hp.le]
    conv_rhs => rw [div_eq_mul_inv]
    rw [Real.rpow_two]
  calc
    Real.sqrt (2 * Real.pi * m) * β ^ (-(1 : ℝ) / 2) / h * (1 / (β * p)) ^ (2 : ℝ)
        = (Real.sqrt (2 * Real.pi * m) / h) * (β ^ (-(1 : ℝ) / 2) * (1 / (β * p)) ^ (2 : ℝ)) := by
      ring
    _ = (Real.sqrt (2 * Real.pi * m) / h) * (β ^ (-(5 : ℝ) / 2) / p ^ 2) := by rw [hrpow]

/-- Exact NPT partition function of the 1D ideal gas:
    `Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)`.

    一维理想气体的精确 NPT 配分函数：`Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)`。 -/
theorem idealGas1D_nptDelta {m h V₀ β p : ℝ} (hV₀ : 0 < V₀) (hβ : 0 < β) (hm : 0 < m)
    (hh : 0 < h) (hp : 0 < p) :
    (idealGas1D m h).nptDelta V₀ β p =
      (Real.sqrt (2 * Real.pi * m) / (h * V₀ * p ^ 2)) * β ^ (-(5 : ℝ) / 2) := by
  unfold FiberedNPT.nptDelta
  rw [idealGas1D_weightIntegral hβ hm hh hp]
  field_simp

/-- Prefactor `√(2πm) / (h * V₀ * p²)` is positive. -/
theorem idealGas1D_prefactor_pos {m h V₀ p : ℝ} (hV₀ : 0 < V₀) (hm : 0 < m) (hh : 0 < h)
    (hp : 0 < p) :
    0 < Real.sqrt (2 * Real.pi * m) / (h * V₀ * p ^ 2) := by
  have hs : 0 < Real.sqrt (2 * Real.pi * m) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- First derivative of `ln Δ_1` at any `β > 0`: `∂β ln Δ_1 = -(5 / (2β))`. -/
theorem idealGas1D_hasDerivAt_logDelta {m h V₀ β p : ℝ} (hV₀ : 0 < V₀) (hβ : 0 < β)
    (hm : 0 < m) (hh : 0 < h) (hp : 0 < p) :
    HasDerivAt (fun b => (idealGas1D m h).logDelta V₀ p b) (-(5 / (2 * β))) β := by
  let C : ℝ := Real.sqrt (2 * Real.pi * m) / (h * V₀ * p ^ 2)
  have hC : C ≠ 0 := ne_of_gt (idealGas1D_prefactor_pos hV₀ hm hh hp)
  have heq : (fun b => (idealGas1D m h).logDelta V₀ p b) =ᶠ[𝓝 β]
      fun b => Real.log C - (5 / 2 : ℝ) * Real.log b := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    unfold FiberedNPT.logDelta
    rw [idealGas1D_nptDelta hV₀ hb hm hh hp, Real.log_mul hC (Real.rpow_pos_of_pos hb _).ne',
      Real.log_rpow hb]
    ring
  have hlog : HasDerivAt (fun b => Real.log b) β⁻¹ β := Real.hasDerivAt_log (ne_of_gt hβ)
  have hbase := (hasDerivAt_const β (Real.log C)).sub (hlog.const_mul (5 / 2 : ℝ))
  have hval : (0 : ℝ) - 5 / 2 * β⁻¹ = -(5 / (2 * β)) := by
    field_simp
    ring
  rw [hval] at hbase
  exact hbase.congr_of_eventuallyEq heq

/-- Second derivative of `ln Δ_1` at any `β > 0`: `∂²β ln Δ_1 = 5 / (2β²)`. -/
theorem idealGas1D_hasDerivAt_deriv_logDelta {m h V₀ β p : ℝ} (hV₀ : 0 < V₀) (hβ : 0 < β)
    (hm : 0 < m) (hh : 0 < h) (hp : 0 < p) :
    HasDerivAt (deriv (fun b => (idealGas1D m h).logDelta V₀ p b)) (5 / (2 * β ^ 2)) β := by
  have heq : deriv (fun b => (idealGas1D m h).logDelta V₀ p b) =ᶠ[𝓝 β]
      fun b => -(5 / (2 * b)) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact (idealGas1D_hasDerivAt_logDelta hV₀ hb hm hh hp).deriv
  have hden : HasDerivAt (fun b => 2 * b) 2 β := by
    simpa using (hasDerivAt_id β).const_mul 2
  have hdiv := (hasDerivAt_const β (5 : ℝ)).div hden (by positivity : (2 : ℝ) * β ≠ 0)
  have hneg := hdiv.neg
  have hval : -((0 * (2 * β) - 5 * 2) / (2 * β) ^ 2) = 5 / (2 * β ^ 2) := by
    field_simp
    ring
  rw [hval] at hneg
  exact hneg.congr_of_eventuallyEq heq

/-! ## Gaussian moment integrability and domination constants -/

/-- Gaussian integrability of `u^s * exp(-(a * u²))` for natural `s` and `a > 0`. -/
theorem integrable_gauss_nat_pow {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Integrable (fun u : ℝ => u ^ s * Real.exp (-(a * u ^ 2))) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := a) (s := (s : ℝ)) ha
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg s))
  simpa only [Real.rpow_natCast, neg_mul] using h

/-- Gaussian integrability of `(u² / (2a)) * exp(-(a * u²))` for `a > 0`. -/
theorem integrable_gauss_sq_div {a c : ℝ} (ha : 0 < a) (_hc : c ≠ 0) :
    Integrable (fun u : ℝ => (u ^ 2 / c) * Real.exp (-(a * u ^ 2))) volume := by
  have h := (integrable_gauss_nat_pow ha 2).div_const c
  apply h.congr
  filter_upwards with u
  ring

/-- Gaussian integrability in the form `exp(-(c * u²))` (matching `neg_mul`). -/
theorem integrable_exp_neg_mul_sq' {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
  have h := integrable_exp_neg_mul_sq (b := c) hc
  simpa only [neg_mul] using h

/-- Integrability of `exp(-(b * (u² / (2m))))` for `b, m > 0`. -/
theorem integrable_ig_exp {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun u : ℝ => Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
  have h := integrable_exp_neg_mul_sq' (c := b / (2 * m)) (by positivity)
  apply h.congr
  filter_upwards with u
  congr 1
  ring

/-- Integrability of `(u² / (2m)) * exp(-(b * (u² / (2m))))` for `b, m > 0`. -/
theorem integrable_ig_energy_exp {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
  have h := (integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2).div_const (2 * m)
  apply h.congr
  filter_upwards with u
  ring

/-- Exponent normalization `-(b * (u² / (2m))) = -((b / (2m)) * u²)` under `Real.exp`. -/
theorem ig_exp_eq (b m u : ℝ) :
    Real.exp (-(b * (u ^ 2 / (2 * m)))) = Real.exp (-((b / (2 * m)) * u ^ 2)) := by
  congr 1
  ring

/-- `K₀ = ∫ exp(-((β/2)/(2m)) u²) du` (finite Gaussian normalizer). -/
def igK0 (m β : ℝ) : ℝ :=
  ∫ u : ℝ, Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))

/-- `K₁ = ∫ (u²/(2m)) * exp(-((β/2)/(2m)) u²) du` (finite kinetic first moment). -/
def igK1 (m β : ℝ) : ℝ :=
  ∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))

/-- `K₂ = ∫ 2 * (u²/(2m))² * exp(-((β/2)/(2m)) u²) du` (finite kinetic second-moment bound). -/
def igK2 (m β : ℝ) : ℝ :=
  ∫ u : ℝ, 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))

theorem igK0_nonneg {m β : ℝ} : 0 ≤ igK0 m β := by
  apply integral_nonneg
  intro u
  exact (Real.exp_pos _).le

theorem igK1_nonneg (hm : 0 < m) {β : ℝ} : 0 ≤ igK1 m β := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * m)) (Real.exp_pos _).le

theorem igK2_nonneg (_hm : 0 < m) {β : ℝ} : 0 ≤ igK2 m β := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _)) (Real.exp_pos _).le

theorem igK0_integrable (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun u : ℝ => Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))) volume := by
  have h := integrable_exp_neg_mul_sq' (c := (β / 2) / (2 * m)) (by positivity)
  apply h.congr
  filter_upwards with u
  congr 1
  ring

theorem igK1_integrable (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
      volume := by
  have h := integrable_gauss_sq_div (a := (β / 2) / (2 * m)) (c := 2 * m) (by positivity) (by positivity)
  apply h.congr
  filter_upwards with u
  congr 2
  ring

theorem igK2_integrable (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun u : ℝ => 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
      volume := by
  have h := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 4
  have h2 : (fun u : ℝ => 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))) =
      fun u => (1 / (2 * m ^ 2)) * (u ^ 4 * Real.exp (-(((β / 2) / (2 * m)) * u ^ 2))) := by
    funext u
    have hexp : Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) =
        Real.exp (-(((β / 2) / (2 * m)) * u ^ 2)) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [h2]
  exact h.const_mul _

/-- Integral over `phaseMeasure V` of a function depending only on momentum. -/
theorem idealGas1D_integral_comp_snd {m h V : ℝ} (hV : 0 ≤ V) (hh : 0 < h)
    (g : ℝ → ℝ) (hg : Integrable g volume) :
    (∫ x : ℝ × ℝ, g x.2 ∂((idealGas1D m h).phaseMeasure V)) = (V / h) * ∫ u, g u := by
  rw [idealGas1D_phaseMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hh).le]
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 V)) := ⟨by simp [Real.volume_Icc]⟩
  rw [integral_prod (fun x : ℝ × ℝ => g x.2) (hg.comp_snd (volume.restrict (Set.Icc 0 V)))]
  simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hV]
  simp only [smul_eq_mul]
  ring

/-- Integrability over `phaseMeasure V` of a function depending only on an
    integrable momentum profile. -/
theorem idealGas1D_integrable_comp_snd {m h V : ℝ} (hh : 0 < h) (g : ℝ → ℝ)
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ × ℝ => g x.2) ((idealGas1D m h).phaseMeasure V) := by
  rw [idealGas1D_phaseMeasure]
  apply (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hh))
    ENNReal.ofReal_ne_top).mpr
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 V)) := ⟨by simp [Real.volume_Icc]⟩
  exact hg.comp_snd (volume.restrict (Set.Icc 0 V))

/-- Explicit first moment on each fiber: `innerM1 V b p = (V/h) * (L₁(b) + p V L₀(b))`. -/
theorem idealGas1D_innerM1_eq {m h V p b : ℝ} (hV : 0 ≤ V) (hh : 0 < h) (hb : 0 < b)
    (hm : 0 < m) :
    (idealGas1D m h).innerM1 V b p =
      (V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        p * V * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m)))))) := by
  unfold FiberedNPT.innerM1
  have hg1 : Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_energy_exp hb hm
  have hg0 : Integrable (fun u : ℝ => Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_exp hb hm
  have hsum := hg1.add (hg0.const_mul (p * V))
  have hg : Integrable (fun u : ℝ => (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      volume := by
    apply hsum.congr
    filter_upwards with u
    simp only [Pi.add_apply]
    ring
  have hfun : (fun x : ℝ × ℝ => (idealGas1D m h).microEnthalpy p V x *
      Real.exp (-(b * (idealGas1D m h).energy V x))) =
      fun x => (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) := by
    funext x
    simp only [idealGas1D_microEnthalpy]
  have hint : (∫ u : ℝ, (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))) =
      (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        p * V * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))) := by
    rw [← integral_const_mul, ← integral_add hg1 (hg0.const_mul (p * V))]
    apply integral_congr_ae
    exact ae_of_all _ (fun u => by ring)
  rw [hfun, idealGas1D_integral_comp_snd hV hh _ hg, hint]

/-- Explicit second moment on each fiber:
    `innerM2 V b p = (V/h) * (L₂(b) + 2 p V L₁(b) + (p V)² L₀(b))`. -/
theorem idealGas1D_innerM2_eq {m h V p b : ℝ} (hV : 0 ≤ V) (hh : 0 < h) (hb : 0 < b)
    (hm : 0 < m) :
    (idealGas1D m h).innerM2 V b p =
      (V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m)))))) := by
  unfold FiberedNPT.innerM2
  have hg2 : Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      volume := by
    have h := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have heq : (fun u : ℝ => (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) =
        fun u => (1 / (4 * m ^ 2)) * (u ^ 4 * Real.exp (-((b / (2 * m)) * u ^ 2))) := by
      funext u
      rw [ig_exp_eq]
      ring
    rw [heq]
    exact h.const_mul _
  have hg1 : Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_energy_exp hb hm
  have hg0 : Integrable (fun u : ℝ => Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_exp hb hm
  have hsum := (hg2.add (hg1.const_mul (2 * (p * V)))).add (hg0.const_mul ((p * V) ^ 2))
  have hg : Integrable (fun u : ℝ => (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      volume := by
    apply hsum.congr
    filter_upwards with u
    simp only [Pi.add_apply]
    ring
  have hfun : (fun x : ℝ × ℝ => ((idealGas1D m h).microEnthalpy p V x) ^ 2 *
      Real.exp (-(b * (idealGas1D m h).energy V x))) =
      fun x => (x.2 ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) := by
    funext x
    simp only [idealGas1D_microEnthalpy]
  have hint : (∫ u : ℝ, (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) =
      (∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))) := by
    calc (∫ u : ℝ, (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))))
        = ∫ u : ℝ, (((u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
            2 * (p * V) * ((u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m)))))) +
            (p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))) := by
          apply integral_congr_ae
          exact ae_of_all _ (fun u => by ring)
      _ = ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
            ∫ u : ℝ, 2 * (p * V) * ((u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m)))))) +
            (∫ u : ℝ, (p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) := by
          exact (integral_add (hg2.add (hg1.const_mul (2 * (p * V)))) (hg0.const_mul ((p * V) ^ 2))).trans
            (by rw [integral_add' hg2 (hg1.const_mul (2 * (p * V)))])
      _ = _ := by
          rw [integral_const_mul, integral_const_mul]
  rw [hfun, idealGas1D_integral_comp_snd hV hh _ hg, hint]

/-! ## Domination bounds for the 1D ideal gas on `(β/2, ∞)` -/

/-- Inner dominator for `Z_1(V, b)` on `(β/2, ∞)`. -/
def igBoundZ (m β : ℝ) (x : ℝ × ℝ) : ℝ :=
  |x.2 ^ 2 / (2 * m)| * Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m))))

/-- Outer dominator for `weightIntegral` of the 1D ideal gas. -/
def igBoundW (m h β p V : ℝ) : ℝ :=
  (V / h) * (igK1 m β + p * V * igK0 m β) * Real.exp (-(((β / 2) * p) * V))

/-- Outer dominator for `firstMomentIntegral` of the 1D ideal gas. -/
def igBoundM1 (m h β p V : ℝ) : ℝ :=
  (V / h) * (igK2 m β + 2 * (p * V) ^ 2 * igK0 m β) * Real.exp (-(((β / 2) * p) * V))

theorem igBoundZ_integrable {m h β V : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β) :
    Integrable (igBoundZ m β) ((idealGas1D m h).phaseMeasure V) := by
  have heq : igBoundZ m β = fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
    funext x
    unfold igBoundZ
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
  rw [heq]
  exact idealGas1D_integrable_comp_snd hh _ (igK1_integrable hm hβ)

theorem igBoundW_integrable {m h β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    IntegrableOn (igBoundW m h β p) (Set.Ioi 0) := by
  have ha : 0 < (β / 2) * p := by positivity
  have h1 := (integrableOn_Ioi_pow_mul_exp (n := 1) ha).const_mul (igK1 m β / h)
  have h2 := (integrableOn_Ioi_pow_mul_exp (n := 2) ha).const_mul (p * igK0 m β / h)
  have hsum := h1.add h2
  have heq : (fun V => (igK1 m β / h) * (V ^ 1 * Real.exp (-(((β / 2) * p) * V))) +
      (p * igK0 m β / h) * (V ^ 2 * Real.exp (-(((β / 2) * p) * V)))) = igBoundW m h β p := by
    funext V
    unfold igBoundW
    ring
  apply hsum.congr
  filter_upwards with V
  exact congrFun heq V

theorem igBoundM1_integrable {m h β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    IntegrableOn (igBoundM1 m h β p) (Set.Ioi 0) := by
  have ha : 0 < (β / 2) * p := by positivity
  have h1 := (integrableOn_Ioi_pow_mul_exp (n := 1) ha).const_mul (igK2 m β / h)
  have h3 := (integrableOn_Ioi_pow_mul_exp (n := 3) ha).const_mul (2 * p ^ 2 * igK0 m β / h)
  have hsum := h1.add h3
  have heq : (fun V => (igK2 m β / h) * (V ^ 1 * Real.exp (-(((β / 2) * p) * V))) +
      (2 * p ^ 2 * igK0 m β / h) * (V ^ 3 * Real.exp (-(((β / 2) * p) * V)))) = igBoundM1 m h β p := by
    funext V
    unfold igBoundM1
    ring
  apply hsum.congr
  filter_upwards with V
  exact congrFun heq V

/-- Pointwise bound for the first-moment volume integrand of the 1D ideal gas. -/
theorem ig_innerM1_bound {m h β V p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hp : 0 < p) (hV : 0 < V) (hb : β / 2 < b) :
    ‖-((idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V)))‖ ≤ igBoundW m h β p V := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  let g₁ : ℝ → ℝ := fun u => (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))
  let g₂ : ℝ → ℝ := fun u => (u ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) +
    (p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))
  have hg₁ : Integrable g₁ volume := by
    have hE := integrable_ig_energy_exp hb' hm
    have h0 := integrable_ig_exp hb' hm
    have hsum := hE.add (h0.const_mul (p * V))
    apply hsum.congr
    filter_upwards with u
    dsimp [g₁]
    ring
  have hg₂ : Integrable g₂ volume :=
    (igK1_integrable hm hβ).add ((igK0_integrable hm hβ).const_mul (p * V))
  have hexp_le : ∀ u : ℝ,
      Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) := by
    intro u
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_of_lt hb) (div_nonneg (sq_nonneg _) (by positivity))))
  have hle : g₁ ≤ g₂ := by
    intro u
    have hA : 0 ≤ u ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hB : 0 ≤ p * V := (mul_pos hp hV).le
    have he := hexp_le u
    have hstep : (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤
        (u ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) :=
      mul_le_mul_of_nonneg_left he (add_nonneg hA hB)
    dsimp [g₁, g₂]
    nlinarith [hstep]
  have hEq : (idealGas1D m h).innerM1 V b p = (V / h) * ∫ u, g₁ u := by
    unfold FiberedNPT.innerM1
    exact idealGas1D_integral_comp_snd hV.le hh g₁ hg₁
  have hle_int : (∫ u, g₁ u) ≤ igK1 m β + p * V * igK0 m β := by
    calc (∫ u, g₁ u) ≤ ∫ u, g₂ u := integral_mono hg₁ hg₂ hle
      _ = igK1 m β + p * V * igK0 m β := by
        rw [integral_add (igK1_integrable hm hβ) ((igK0_integrable hm hβ).const_mul (p * V)),
          integral_const_mul]
        rfl
  have hnonneg : 0 ≤ (idealGas1D m h).innerM1 V b p := by
    rw [hEq]
    apply mul_nonneg (div_nonneg hV.le hh.le)
    apply integral_nonneg
    intro u
    exact mul_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (mul_pos hp hV).le)
      (Real.exp_pos _).le
  have hub : (idealGas1D m h).innerM1 V b p ≤ (V / h) * (igK1 m β + p * V * igK0 m β) := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hle_int (div_nonneg hV.le hh.le)
  have hvol : Real.exp (-(b * p * V)) ≤ Real.exp (-(((β / 2) * p) * V)) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hb) hp.le) hV.le))
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hnonneg, abs_of_pos (Real.exp_pos _)]
  unfold igBoundW
  exact mul_le_mul hub hvol (Real.exp_pos _).le
    (mul_nonneg (div_nonneg hV.le hh.le)
      (add_nonneg (igK1_nonneg hm) (mul_nonneg (mul_pos hp hV).le igK0_nonneg)))

/-- Pointwise bound for the second-moment volume integrand of the 1D ideal gas. -/
theorem ig_innerM2_bound {m h β V p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hp : 0 < p) (hV : 0 < V) (hb : β / 2 < b) :
    ‖-((idealGas1D m h).innerM2 V b p * Real.exp (-(b * p * V)))‖ ≤ igBoundM1 m h β p V := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  let g₁ : ℝ → ℝ := fun u => (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))
  let g₂ : ℝ → ℝ := fun u => 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) +
    2 * (p * V) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))
  have hg₁ : Integrable g₁ volume := by
    have h4 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2
    have h0 := integrable_exp_neg_mul_sq' (c := b / (2 * m)) (by positivity)
    have hsum := ((h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / m))).add
      (h0.const_mul ((p * V) ^ 2))
    apply hsum.congr
    filter_upwards with u
    dsimp [g₁]
    ring
  have hg₂ : Integrable g₂ volume := (igK2_integrable hm hβ).add
    ((igK0_integrable hm hβ).const_mul (2 * (p * V) ^ 2))
  have hexp_le : ∀ u : ℝ,
      Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) := by
    intro u
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_of_lt hb) (div_nonneg (sq_nonneg _) (by positivity))))
  have hle : g₁ ≤ g₂ := by
    intro u
    have hA : 0 ≤ u ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hB : 0 ≤ p * V := (mul_pos hp hV).le
    have he := hexp_le u
    have hsq_le : (u ^ 2 / (2 * m) + p * V) ^ 2 ≤ 2 * (u ^ 2 / (2 * m)) ^ 2 + 2 * (p * V) ^ 2 := by
      nlinarith [sq_nonneg (u ^ 2 / (2 * m) - p * V)]
    have hstep2 : (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤
        (2 * (u ^ 2 / (2 * m)) ^ 2 + 2 * (p * V) ^ 2) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) :=
      mul_le_mul hsq_le he (Real.exp_pos _).le (by positivity)
    dsimp [g₁, g₂]
    nlinarith [hstep2]
  have hEq : (idealGas1D m h).innerM2 V b p = (V / h) * ∫ u, g₁ u := by
    unfold FiberedNPT.innerM2
    exact idealGas1D_integral_comp_snd hV.le hh g₁ hg₁
  have hle_int : (∫ u, g₁ u) ≤ igK2 m β + 2 * (p * V) ^ 2 * igK0 m β := by
    calc (∫ u, g₁ u) ≤ ∫ u, g₂ u := integral_mono hg₁ hg₂ hle
      _ = igK2 m β + 2 * (p * V) ^ 2 * igK0 m β := by
        rw [integral_add (igK2_integrable hm hβ) ((igK0_integrable hm hβ).const_mul (2 * (p * V) ^ 2)),
          integral_const_mul]
        rfl
  have hnonneg : 0 ≤ (idealGas1D m h).innerM2 V b p := by
    rw [hEq]
    apply mul_nonneg (div_nonneg hV.le hh.le)
    apply integral_nonneg
    intro u
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hub : (idealGas1D m h).innerM2 V b p ≤ (V / h) * (igK2 m β + 2 * (p * V) ^ 2 * igK0 m β) := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hle_int (div_nonneg hV.le hh.le)
  have hvol : Real.exp (-(b * p * V)) ≤ Real.exp (-(((β / 2) * p) * V)) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hb) hp.le) hV.le))
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hnonneg, abs_of_pos (Real.exp_pos _)]
  unfold igBoundM1
  exact mul_le_mul hub hvol (Real.exp_pos _).le
    (mul_nonneg (div_nonneg hV.le hh.le)
      (add_nonneg (igK2_nonneg hm) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) igK0_nonneg)))

/-- Measurability of the outer `weightIntegral` integrand on `Ioi 0` for `b > 0`. -/
theorem ig_outerW_meas {m h p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hb : 0 < b) :
    AEStronglyMeasurable (fun V => (idealGas1D m h).canonicalZ V b * Real.exp (-(b * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
  have hcont : Continuous (fun V : ℝ => (V / h) * Real.sqrt (2 * Real.pi * m / b) *
      Real.exp (-(b * p * V))) := by fun_prop
  apply (hcont.aestronglyMeasurable.restrict).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
  rw [idealGas1D_canonicalZ hV hb hm hh]

/-- Integrability of the outer `weightIntegral` integrand on `Ioi 0` for `b, p > 0`. -/
theorem ig_outerW_int {m h p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hb : 0 < b) (hp : 0 < p) :
    IntegrableOn (fun V => (idealGas1D m h).canonicalZ V b * Real.exp (-(b * p * V)))
      (Set.Ioi 0) := by
  have h1 := (integrableOn_Ioi_pow_mul_exp (n := 1) (mul_pos hb hp)).const_mul
    (Real.sqrt (2 * Real.pi * m / b) / h)
  exact IntegrableOn.congr_fun h1 (fun V hV => by
    rw [idealGas1D_canonicalZ hV hb hm hh]
    ring) measurableSet_Ioi

/-- Inner `Z_1(V, b)` is differentiable at `b` for every `V`. -/
theorem ig_hasDerivAt_canonicalZ {m h V b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hb : β / 2 < b) :
    HasDerivAt (fun b' => (idealGas1D m h).canonicalZ V b')
      (-∫ x, (idealGas1D m h).energy V x * Real.exp (-(b * (idealGas1D m h).energy V x))
        ∂((idealGas1D m h).phaseMeasure V)) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs_b : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  apply (idealGas1D m h).hasDerivAt_canonicalZ_of_dominated V b 0 hs_b
    (boundZ := igBoundZ m β)
  · exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb' hm)
  · filter_upwards [hs_b] with b' hb''
    have hcont : Continuous (fun x : ℝ × ℝ => Real.exp (-(b' * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · have hcont : Continuous (fun x : ℝ × ℝ => (x.2 ^ 2 / (2 * m)) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by
      fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · apply ae_of_all
    intro x b' hb''
    have hE : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hexp : Real.exp (-(b' * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt (Set.mem_Ioi.mp hb'')) hE
      nlinarith [hmul]
    unfold igBoundZ
    rw [abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left hexp hE
  · exact igBoundZ_integrable hm hh hβ

/-- Outer `weightIntegral` of the 1D ideal gas is differentiable on `(β/2, ∞)`,
    and its derivative integrand `M₁` is integrable on `Ioi 0`. -/
theorem idealGas1D_hasDerivAt_weightIntegral {m h β p b : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 < β) (hp : 0 < p) (hb : β / 2 < b) :
    IntegrableOn (fun V => (idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b' => (idealGas1D m h).weightIntegral b' p)
        (-(idealGas1D m h).firstMomentIntegral b p) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  have hMeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun V => (idealGas1D m h).canonicalZ V b' * Real.exp (-(b' * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs] with b' hb''
    exact ig_outerW_meas hm hh (lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb''))
  have hInnerInt0 : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => Real.exp (-(b' * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb'' hm)
  have hInnerIntE : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => (idealGas1D m h).energy V x * Real.exp (-(b' * (idealGas1D m h).energy V x)))
      ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    exact idealGas1D_integrable_comp_snd hh
      (fun u => (u ^ 2 / (2 * m)) * Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb'' hm)
  have hDerivMeas : AEStronglyMeasurable
      (fun V => (idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous (fun V : ℝ =>
      ((V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        p * V * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))))) * Real.exp (-(b * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM1_eq hV.le hh hb' hm]
  exact (idealGas1D m h).hasDerivAt_weightIntegral_of_dominated b p hs hMeas
    (ig_outerW_int hm hh hb' hp) (fun V b' hb'' => ig_hasDerivAt_canonicalZ hm hh hβ hb'')
    hInnerInt0 hInnerIntE hDerivMeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
      intro b' hb''
      exact ig_innerM1_bound hm hh hβ hp hV hb'')
    (igBoundW_integrable hβ hp)

/-- Inner `innerM1` of the 1D ideal gas is differentiable at `b` for every `V`. -/
theorem ig_hasDerivAt_innerM1 {m h V p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hp : 0 < p) (hb : β / 2 < b) :
    HasDerivAt (fun b' => (idealGas1D m h).innerM1 V b' p)
      (-∫ x, (idealGas1D m h).energy V x * (idealGas1D m h).microEnthalpy p V x *
        Real.exp (-(b * (idealGas1D m h).energy V x)) ∂((idealGas1D m h).phaseMeasure V)) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs_b : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  have hIntM1 : Integrable (fun x : ℝ × ℝ => (idealGas1D m h).microEnthalpy p V x *
      Real.exp (-(b * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    have hE := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => u ^ 2 / (2 * m) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb' hm)
    have h0 := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => (p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      ((integrable_ig_exp hb' hm).const_mul (p * V))
    have hsum := hE.add h0
    apply hsum.congr
    filter_upwards with x
    simp only [Pi.add_apply, idealGas1D_microEnthalpy]
    ring
  have hIntHE : Integrable (fun x : ℝ × ℝ => (idealGas1D m h).energy V x *
      (idealGas1D m h).microEnthalpy p V x * Real.exp (-(b * (idealGas1D m h).energy V x)))
      ((idealGas1D m h).phaseMeasure V) := by
    have h4 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy])
  apply (idealGas1D m h).hasDerivAt_innerM1_of_dominated V b p hs_b hIntM1
    (boundM1 := fun x => (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) *
      Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))))
  · filter_upwards [hs_b] with b' hb''
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b' * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by
      fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · by_cases hV : 0 < V
    · apply ae_of_all
      intro x b' hb''
      have hb'' : β / 2 < b' := Set.mem_Ioi.mp hb''
      have hA : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
      have hB : 0 ≤ p * V := (mul_pos hp hV).le
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb'') hA
      have hexp : Real.exp (-(b' * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
        apply Real.exp_le_exp.mpr
        linarith
      simp only [idealGas1D_microEnthalpy, abs_of_nonneg (mul_nonneg (add_nonneg hA hB) hA)]
      nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg (add_nonneg hA hB) hA)]
    · rw [idealGas1D_phaseMeasure_eq_zero_of_nonpos (le_of_not_gt hV)]
      simp
  · have h4 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
        volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact idealGas1D_integrable_comp_snd hh _ hg

/-- Outer `firstMomentIntegral` of the 1D ideal gas is differentiable on `(β/2, ∞)`,
    and its derivative integrand `M₂` is integrable on `Ioi 0`. -/
theorem idealGas1D_hasDerivAt_firstMomentIntegral {m h β p b : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 < β) (hp : 0 < p) (hb : β / 2 < b) :
    IntegrableOn (fun V => (idealGas1D m h).innerM2 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b' => (idealGas1D m h).firstMomentIntegral b' p)
        (-(idealGas1D m h).secondMomentIntegral b p) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  have hMeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun V => (idealGas1D m h).innerM1 V b' p * Real.exp (-(b' * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs] with b' hb''
    have hb'' : 0 < b' := (lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb''))
    have hcont : Continuous (fun V : ℝ =>
      (V / h) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b' * (u ^ 2 / (2 * m))))) * Real.exp (-(b' * p * V)) +
        (V / h) * (p * V) * (∫ u : ℝ, Real.exp (-(b' * (u ^ 2 / (2 * m))))) * Real.exp (-(b' * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM1_eq hV.le hh hb'' hm]
    ring
  have hIntM1 : IntegrableOn (fun V => (idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V)))
      (Set.Ioi 0) := (idealGas1D_hasDerivAt_weightIntegral hm hh hβ hp (Set.mem_Ioi.mp hb)).1
  have hInnerInt0 : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => Real.exp (-(b' * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb'' hm)
  have hInnerIntM1 : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => (idealGas1D m h).microEnthalpy p V x * Real.exp (-(b' * (idealGas1D m h).energy V x)))
      ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    have hE := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => u ^ 2 / (2 * m) * Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb'' hm)
    have h0 := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => (p * V) * Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      ((integrable_ig_exp hb'' hm).const_mul (p * V))
    have hsum := hE.add h0
    apply hsum.congr
    filter_upwards with x
    simp only [Pi.add_apply, idealGas1D_microEnthalpy]
    ring
  have hInnerIntHE : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => (idealGas1D m h).energy V x * (idealGas1D m h).microEnthalpy p V x *
        Real.exp (-(b' * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := (lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb''))
    have h4 := integrable_gauss_nat_pow (a := b' / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b' / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-((b' / (2 * m)) * u ^ 2))) volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply]
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy]
      ring)
  have hDerivMeas : AEStronglyMeasurable
      (fun V => (idealGas1D m h).innerM2 V b p * Real.exp (-(b * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous (fun V : ℝ =>
      ((V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))))) * Real.exp (-(b * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM2_eq hV.le hh hb' hm]
  exact (idealGas1D m h).hasDerivAt_firstMomentIntegral_of_dominated b p hs hMeas hIntM1
    (fun V b' hb'' => ig_hasDerivAt_innerM1 hm hh hβ hp hb'') hInnerInt0 hInnerIntM1 hInnerIntHE
    hDerivMeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
      intro b' hb''
      exact ig_innerM2_bound hm hh hβ hp hV hb'')
    (igBoundM1_integrable hβ hp)

/-- **The 1D classical ideal gas satisfies `DominatedRegularity` on `(β/2, ∞)`.**

    All convergence, finite-moment, measurability, and local domination
    conditions required for differentiation under the `dΓ` and `dV` integral
    signs are verified constructively.

    **一维经典理想气体在 `(β/2, ∞)` 上满足 `DominatedRegularity`。** 构造性地验证了
    `dΓ` 与 `dV` 积分号下求导所需的全部收敛性、矩有限性、可测性与局部控制条件。 -/
def idealGas1D_dominatedRegularity {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    (idealGas1D m h).DominatedRegularity V₀ β p (Set.Ioi (β / 2)) where
  V₀_pos := hV₀
  mem_nhds := Ioi_mem_nhds (by linarith)
  isOpen := isOpen_Ioi
  delta_pos := by
    intro b hb
    have hb : β / 2 < b := Set.mem_Ioi.mp hb
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    rw [idealGas1D_nptDelta hV₀ hb' hm hh hp]
    exact mul_pos (idealGas1D_prefactor_pos hV₀ hm hh hp) (Real.rpow_pos_of_pos hb' _)
  innerZ_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb' hm)
  innerZ_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ => Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  innerE_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    exact idealGas1D_integrable_comp_snd hh
      (fun u => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb' hm)
  innerE_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  boundZ := fun _ => igBoundZ m β
  innerZ_bound := by
    intro V
    apply ae_of_all
    intro x b hb
    have hb : β / 2 < b := Set.mem_Ioi.mp hb
    have hE : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hexp : Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb) hE
      nlinarith [hmul]
    unfold igBoundZ
    rw [abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left hexp hE
  boundZ_int := fun V => igBoundZ_integrable hm hh hβ
  innerM1_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    have hE := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => u ^ 2 / (2 * m) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb' hm)
    have h0 := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => (p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      ((integrable_ig_exp hb' hm).const_mul (p * V))
    have hsum := hE.add h0
    apply hsum.congr
    filter_upwards with x
    simp only [Pi.add_apply, idealGas1D_microEnthalpy]
    ring
  innerM1_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  innerHE_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    have h4 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy])
  innerHE_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by
      fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  boundInnerM1 := fun V x =>
    (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m))))
  innerM1_bound := by
    intro V
    by_cases hV : 0 < V
    · apply ae_of_all
      intro x b hb
      have hb : β / 2 < b := Set.mem_Ioi.mp hb
      have hA : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
      have hB : 0 ≤ p * V := (mul_pos hp hV).le
      have hexp : Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb) hA
        nlinarith [hmul]
      simp only [idealGas1D_microEnthalpy, abs_of_nonneg (mul_nonneg (add_nonneg hA hB) hA)]
      nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg (add_nonneg hA hB) hA)]
    · rw [idealGas1D_phaseMeasure_eq_zero_of_nonpos (le_of_not_gt hV)]
      simp
  boundInnerM1_int := by
    intro V
    have h4 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
        volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact idealGas1D_integrable_comp_snd hh _ hg
  outerW_meas := by
    intro b hb
    exact ig_outerW_meas hm hh (lt_trans (by linarith) (Set.mem_Ioi.mp hb))
  outerW_int := by
    intro b hb
    exact ig_outerW_int hm hh (lt_trans (by linarith) (Set.mem_Ioi.mp hb)) hp
  boundW := igBoundW m h β p
  outerW_bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    intro b hb
    exact ig_innerM1_bound hm hh hβ hp hV (Set.mem_Ioi.mp hb)
  boundW_int := igBoundW_integrable hβ hp
  outerM1_meas := by
    intro b hb
    exact ((idealGas1D_hasDerivAt_weightIntegral hm hh hβ hp (Set.mem_Ioi.mp hb)).1).aestronglyMeasurable
  outerM1_int := fun b hb => (idealGas1D_hasDerivAt_weightIntegral hm hh hβ hp hb).1
  boundOuterM1 := igBoundM1 m h β p
  outerM1_bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    intro b hb
    exact ig_innerM2_bound hm hh hβ hp hV (Set.mem_Ioi.mp hb)
  boundOuterM1_int := igBoundM1_integrable hβ hp
  outerM2_meas := by
    intro b hb
    have hmeas := ((idealGas1D_hasDerivAt_firstMomentIntegral hm hh hβ hp (Set.mem_Ioi.mp hb)).1).aestronglyMeasurable
    have hcont : Continuous (fun V : ℝ =>
      ((V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))))) * Real.exp (-(b * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM2_eq hV.le hh (lt_trans (by linarith) (Set.mem_Ioi.mp hb)) hm]
  outerM2_int := fun b hb => (idealGas1D_hasDerivAt_firstMomentIntegral hm hh hβ hp hb).1
  innerM2_int := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    have h4 := integrable_gauss_nat_pow (a := β / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := β / (2 * m)) (by positivity) 2
    have h0 := integrable_exp_neg_mul_sq' (c := β / (2 * m)) (by positivity)
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-((β / (2 * m)) * u ^ 2))) volume := by
      have hsum := ((h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / m))).add
        (h0.const_mul ((p * V) ^ 2))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply]
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy]
      ring)

/-! ## Exact fluctuation–response values for the 1D ideal gas -/

/-- For the 1D classical ideal gas, `⟨𝓗⟩ = -∂β ln Δ_1 = 5 / (2β)`.

    一维经典理想气体的平均焓 `⟨𝓗⟩ = -∂β ln Δ_1 = 5 / (2β)`。 -/
theorem idealGas1D_meanEnthalpy_eq {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    (idealGas1D m h).meanEnthalpy V₀ β p = 5 / (2 * β) := by
  have hR := idealGas1D_dominatedRegularity hm hh hV₀ hβ hp
  have h1 := npt_mean_enthalpy_eq_neg_deriv_logDelta (idealGas1D m h) hV₀ hR.mem_nhds hR.isOpen
    hR.delta_pos hR.hasDerivAt_weightIntegral
  have hd := (idealGas1D_hasDerivAt_logDelta hV₀ hβ hm hh hp).deriv
  unfold FiberedNPT.logDelta at hd
  rw [h1, hd, neg_neg]

/-- For the 1D classical ideal gas, `Var(𝓗) = ∂²β ln Δ_1 = 5 / (2β²)`.

    一维经典理想气体的焓方差 `Var(𝓗) = ∂²β ln Δ_1 = 5 / (2β²)`。 -/
theorem idealGas1D_varEnthalpy_eq {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    (idealGas1D m h).varEnthalpy V₀ β p = 5 / (2 * β ^ 2) := by
  have hR := idealGas1D_dominatedRegularity hm hh hV₀ hβ hp
  have h2 := npt_var_enthalpy_eq_second_deriv_logDelta (idealGas1D m h) hV₀ hR.mem_nhds hR.isOpen
    hR.delta_pos hR.hasDerivAt_weightIntegral hR.hasDerivAt_firstMomentIntegral
  have hd := (idealGas1D_hasDerivAt_deriv_logDelta hV₀ hβ hm hh hp).deriv
  unfold FiberedNPT.logDelta at hd
  rw [h2, hd]

/-- The 1D classical ideal gas has strictly positive enthalpy variance `Var(𝓗) > 0`.

    一维经典理想气体具有严格正的焓方差 `Var(𝓗) > 0`。 -/
theorem idealGas1D_varEnthalpy_pos {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    0 < (idealGas1D m h).varEnthalpy V₀ β p := by
  rw [idealGas1D_varEnthalpy_eq hm hh hV₀ hβ hp]
  positivity

/-- At `β = 1/(kB*T)`, the 1D ideal gas satisfies `⟨𝓗⟩ = (5/2) * kB * T`,
    `Var(𝓗) = (5/2) * (kB * T)²`, and `C_p = (5/2) * kB > 0`.

    在 `β = 1/(kB*T)` 下，一维理想气体满足 `⟨𝓗⟩ = (5/2) * kB * T`、
    `Var(𝓗) = (5/2) * (kB * T)²`，且 `C_p = (5/2) * kB > 0`。 -/
theorem idealGas1D_fluctuation_response_at_temperature {m h V₀ p kB T : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T) :
    (idealGas1D m h).meanEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * kB * T ∧
    (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * (kB * T) ^ 2 ∧
    0 < (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p ∧
    (idealGas1D m h).heatCapacityP kB V₀ p T = (5 / 2 : ℝ) * kB ∧
    0 < (idealGas1D m h).heatCapacityP kB V₀ p T := by
  have hβ : 0 < inverseTemperature kB T := by
    unfold inverseTemperature
    positivity
  have hβT : inverseTemperature kB T = 1 / (kB * T) := rfl
  have hkB' : kB ≠ 0 := ne_of_gt hkB
  have hT' : T ≠ 0 := ne_of_gt hT
  have hm1 := idealGas1D_meanEnthalpy_eq hm hh hV₀ hβ hp
  have hv := idealGas1D_varEnthalpy_eq hm hh hV₀ hβ hp
  have hR := idealGas1D_dominatedRegularity hm hh hV₀ hβ hp
  have hcp := npt_heatCapacityP_eq_var_div (idealGas1D m h) hV₀ hkB hT rfl hR.mem_nhds hR.isOpen
    hR.delta_pos hR.hasDerivAt_weightIntegral hR.hasDerivAt_firstMomentIntegral
  have hmean_val : (idealGas1D m h).meanEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * kB * T := by
    rw [hm1, hβT]
    field_simp
  have hvar_val : (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * (kB * T) ^ 2 := by
    rw [hv, hβT]
    field_simp
  have hcp_val : (idealGas1D m h).heatCapacityP kB V₀ p T = (5 / 2 : ℝ) * kB := by
    rw [hcp, hv, hβT]
    field_simp
  exact ⟨hmean_val, hvar_val, hvar_val ▸ (by positivity : (0:ℝ) < (5 / 2 : ℝ) * (kB * T) ^ 2),
    hcp_val, hcp_val ▸ (by positivity : (0:ℝ) < (5 / 2 : ℝ) * kB)⟩

end NPT
end


/- ---- Source file: Statements.lean ---- -/
section
/-!
# Card-Level Statements for TH-000266 (Isothermal–Isobaric Enthalpy Response and Fluctuations)

This module collects the canonical statements corresponding directly to the
Theory Card:

* `NPT.nptDensity_normalized` — normalization of the NPT weight.
* `NPT.mean_enthalpy_eq_neg_deriv_logDelta` — `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`.
* `NPT.var_enthalpy_eq_second_deriv_logDelta` — `Var(𝓗) = ∂²β ln Δ_N |ₚ`.
* `NPT.var_enthalpy_nonneg` — `Var(𝓗) ≥ 0` and `∂²β ln Δ_N |ₚ ≥ 0`.
* `NPT.heatCapacityP_eq_var_div` — `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`.
* `NPT.general_ensemble_response` — the same cumulant identities on a general
  measure space with observables `E, V : Ω → ℝ`.
* `NPT.npt_fluctuation_response` — **primary theorem**: the bundled Theory Card
  statement under convergence, finite first/second moments, and differentiability
  under the integral sign at fixed `N, p`, together with reference-volume
  invariance.
* `NPT.npt_fluctuation_response_of_dominated` — the same conclusions with
  differentiation under the integral sign discharged from explicit local
  domination bounds (`FiberedNPT.DominatedRegularity`).
* `NPT.idealGas1D_npt_response` — exact non-vacuity witness for the 1D classical
  ideal gas (`⟨𝓗⟩ = (5/2) kB T`, `Var(𝓗) = (5/2) (kB T)² > 0`, `C_p = (5/2) kB > 0`).

本模块汇总与理论卡 TH-000266 直接对应的规范陈述：NPT 权重归一化、平均焓恒等式、
焓方差恒等式及其非负性、定压热容恒等式、一般测度空间系综响应、主定理
`NPT.npt_fluctuation_response`（含参考体积不变性）、由显式局部控制条件推出积分号下求导的
版本，以及一维经典理想气体的精确非空见证。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

variable (F : FiberedNPT)

/-- The normalized NPT weight integrates to `1` over `(0, ∞) × Γ_N(V)`.

    归一化 NPT 权重在 `(0, ∞) × Γ_N(V)` 上的积分等于 `1`。 -/
theorem nptDensity_normalized {V₀ β p : ℝ} (hV₀ : 0 < V₀)
    (hWpos : 0 < F.nptDelta V₀ β p)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0)) :
    (∫ V in Set.Ioi 0, ∫ γ, F.nptDensity V₀ β p V γ ∂(F.phaseMeasure V)) = 1 := by
  have hZ : F.weightIntegral β p ≠ 0 :=
    ne_of_gt ((F.nptDelta_pos_iff_weightIntegral_pos hV₀ β p).mp hWpos)
  exact F.integral_nptDensity_eq_one (ne_of_gt hV₀) hZ hInt0

/-- Card identity 1: `⟨𝓗⟩ = -∂β ln Δ_N |ₚ` at fixed `N` and `p`.

    卡片恒等式 1：固定 `N` 和 `p` 时 `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`。 -/
theorem mean_enthalpy_eq_neg_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β :=
  npt_mean_enthalpy_eq_neg_deriv_logDelta F hV₀ hs hso hWpos h1

/-- Card identity 2: `Var(𝓗) = ∂²β ln Δ_N |ₚ` at fixed `N` and `p`.

    卡片恒等式 2：固定 `N` 和 `p` 时 `Var(𝓗) = ∂²β ln Δ_N |ₚ`。 -/
theorem var_enthalpy_eq_second_deriv_logDelta {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β :=
  npt_var_enthalpy_eq_second_deriv_logDelta F hV₀ hs hso hWpos h1 h2

/-- Card inequality: `Var(𝓗) ≥ 0` and `∂²β ln Δ_N |ₚ ≥ 0`.

    卡片不等式：`Var(𝓗) ≥ 0` 且 `∂²β ln Δ_N |ₚ ≥ 0`。 -/
theorem var_enthalpy_nonneg {V₀ β p : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V)) :
    0 ≤ F.varEnthalpy V₀ β p ∧
      0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β :=
  npt_var_enthalpy_nonneg F hV₀ hs hso hWpos h1 h2 hInt0 hInt1 hInt2 hInner0 hInner1 hInner2

/-- Card identity 3: `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)` where `β = 1/(kB*T)`.

    卡片恒等式 3：当 `β = 1/(kB*T)` 时 `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`。 -/
theorem heatCapacityP_eq_var_div {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β) :
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) :=
  npt_heatCapacityP_eq_var_div F hV₀ hkB hT hβ hs hso hWpos h1 h2

/-- General measure-space Boltzmann ensemble response:
    for observables `E V : Ω → ℝ` with weight `w = exp(-β * 𝓗)`, `0 < Z`, finite
    first and second moments, and differentiation under the integral sign on an
    open neighborhood of `β`, one has `⟨𝓗⟩ = -∂β ln Z`, `Var(𝓗) = ∂²β ln Z ≥ 0`.

    一般测度空间上的 Boltzmann 系综响应：对可观测 `E V : Ω → ℝ`，若 `Z > 0`、一阶与二阶矩有限，
    且在 `β` 的某开邻域内可在积分号下求导，则 `⟨𝓗⟩ = -∂β ln Z`，`Var(𝓗) = ∂²β ln Z ≥ 0`。 -/
theorem general_ensemble_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E V : Ω → ℝ} {β p : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (hso : IsOpen s) (hZpos : ∀ b ∈ s, 0 < nptZ μ E V b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => nptZ μ E V b' p) (-nptM1 μ E V b p) b)
    (h2 : HasDerivAt (fun b => nptM1 μ E V b p) (-nptM2 μ E V β p) β)
    (hInt0 : Integrable (nptWeight E V β p) μ)
    (hInt1 : Integrable (fun ω => microEnthalpy p (V ω) (E ω) * nptWeight E V β p ω) μ)
    (hInt2 : Integrable (fun ω => (microEnthalpy p (V ω) (E ω)) ^ 2 * nptWeight E V β p ω) μ) :
    nptMeanH μ E V β p = -deriv (nptLogZ μ E V p) β ∧
    nptVarH μ E V β p = deriv (deriv (nptLogZ μ E V p)) β ∧
    0 ≤ nptVarH μ E V β p := by
  have hW : ∀ b ∈ s, nptZ μ E V b p ≠ 0 := fun b hb => ne_of_gt (hZpos b hb)
  have hlog := hasDerivAt_log_partition hs hso hW h1
  have hmean : nptMeanH μ E V β p = -deriv (nptLogZ μ E V p) β := by
    unfold nptMeanH nptLogZ
    rw [hlog.deriv]
    ring
  have hsecond := hasDerivAt_deriv_log_partition (M2 := fun b => nptM2 μ E V b p) hs hso hW h1 h2
  have hvar_eq : nptVarH μ E V β p = deriv (deriv (nptLogZ μ E V p)) β := by
    unfold nptVarH nptSecondMomentH nptMeanH nptLogZ
    exact hsecond.deriv.symm
  have hw : 0 ≤ nptWeight E V β p := fun ω => (Real.exp_pos _).le
  have hnonneg := variance_nonneg_of_integrable hw (hZpos β (mem_of_mem_nhds hs)) hInt0 hInt1 hInt2
  refine ⟨hmean, hvar_eq, ?_⟩
  unfold nptVarH nptSecondMomentH nptMeanH
  exact hnonneg

/-- **Primary theorem (TH-000266).**
    For a classical `N`-particle isothermal–isobaric ensemble at fixed `N` and
    `p`, with reference volume `V₀ > 0` independent of `β` and `p`, temperature
    `T > 0`, Boltzmann constant `kB > 0`, and `β = 1/(kB*T)`, assume on an open
    neighborhood `s` of `β` that `Δ_N(b, p) > 0`, the required volume and
    phase-space integrals converge, the first and second enthalpy moments are
    finite, and differentiation under the integral sign holds with `N, p` fixed.
    Then:

    1. `⟨𝓗⟩ = -∂β ln Δ_N |ₚ`;
    2. `Var(𝓗) = ∂²β ln Δ_N |ₚ`;
    3. `Var(𝓗) ≥ 0` and `∂²β ln Δ_N |ₚ ≥ 0`;
    4. `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`;
    5. Changing the fixed reference volume `V₀` to `c * V₀` (`c > 0`) multiplies
       `Δ_N` by `c⁻¹` and leaves `⟨𝓗⟩`, `Var(𝓗)`, and `C_p` unchanged.

    **主定理（TH-000266）。** 对于固定 `N,p` 的经典 `N` 粒子等温等压系综，参考体积 `V₀ > 0`
    不依赖于 `β,p`，`T > 0`，`kB > 0` 且 `β = 1/(kB*T)`。假设在 `β` 的某开邻域 `s` 上
    `Δ_N(b,p) > 0`，所需体积与相空间积分收敛，一阶与二阶焓矩有限，且可在固定 `N,p` 下于积分号下求导。
    则：(1) `⟨𝓗⟩ = -∂β ln Δ_N`；(2) `Var(𝓗) = ∂²β ln Δ_N`；(3) `Var(𝓗) ≥ 0` 且 `∂²β ln Δ_N ≥ 0`；
    (4) `C_p = Var(𝓗)/(kB*T²)`；(5) 将固定参考体积 `V₀` 改为 `c * V₀`（`c > 0`）仅使 `Δ_N`
    乘以 `c⁻¹`，而保持 `⟨𝓗⟩`、`Var(𝓗)` 与 `C_p` 不变。 -/
theorem npt_fluctuation_response {V₀ β p kB T : ℝ} {s : Set ℝ}
    (hV₀ : 0 < V₀) (hkB : 0 < kB) (hT : 0 < T) (hβ : β = inverseTemperature kB T)
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hWpos : ∀ b ∈ s, 0 < F.nptDelta V₀ b p)
    (h1 : ∀ b ∈ s, HasDerivAt (fun b' => F.weightIntegral b' p)
      (-F.firstMomentIntegral b p) b)
    (h2 : HasDerivAt (fun b => F.firstMomentIntegral b p)
      (-F.secondMomentIntegral β p) β)
    (hInt0 : IntegrableOn (fun V => F.canonicalZ V β * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun V => F.innerM1 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun V => F.innerM2 V β p * Real.exp (-(β * p * V))) (Set.Ioi 0))
    (hInner0 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner1 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => F.microEnthalpy p V γ * Real.exp (-(β * F.energy V γ))) (F.phaseMeasure V))
    (hInner2 : ∀ᵐ V ∂(volume.restrict (Set.Ioi 0)),
      Integrable (fun γ => (F.microEnthalpy p V γ) ^ 2 * Real.exp (-(β * F.energy V γ)))
        (F.phaseMeasure V)) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    0 ≤ F.varEnthalpy V₀ β p ∧
    0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
    ∀ c : ℝ, 0 < c →
      F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
      F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
      F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T :=
  npt_main F hV₀ hkB hT hβ hs hso hWpos h1 h2 hInt0 hInt1 hInt2 hInner0 hInner1 hInner2

/-- Domination-discharged form of the primary theorem: all conclusions of
    `NPT.npt_fluctuation_response` follow from explicit local domination bounds
    `R : F.DominatedRegularity V₀ β p s`.

    主定理的控制收敛形式：由显式局部控制条件 `R : F.DominatedRegularity V₀ β p s` 推出
    `NPT.npt_fluctuation_response` 的全部结论。 -/
theorem npt_fluctuation_response_of_dominated {V₀ β p kB T : ℝ} {s : Set ℝ}
    (R : F.DominatedRegularity V₀ β p s) (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = inverseTemperature kB T) :
    F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β ∧
    F.varEnthalpy V₀ β p =
      deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    0 ≤ F.varEnthalpy V₀ β p ∧
    0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β ∧
    F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2) ∧
    ∀ c : ℝ, 0 < c →
      F.nptDelta (c * V₀) β p = c⁻¹ * F.nptDelta V₀ β p ∧
      F.meanEnthalpy (c * V₀) β p = F.meanEnthalpy V₀ β p ∧
      F.varEnthalpy (c * V₀) β p = F.varEnthalpy V₀ β p ∧
      F.heatCapacityP kB (c * V₀) p T = F.heatCapacityP kB V₀ p T :=
  FiberedNPT.DominatedRegularity.npt_main F R hkB hT hβ

/-- Non-vacuity witness: for the one-dimensional classical ideal gas
    (`N = 1`, mass `m > 0`, phase-space cell `h > 0`, box `[0, V]`),
    `⟨𝓗⟩ = (5/2) kB T`, `Var(𝓗) = (5/2) (kB T)² > 0`, and `C_p = (5/2) kB > 0`.

    非空见证：对于一维经典理想气体（`N = 1`，质量 `m > 0`，相空间格元 `h > 0`，盒子 `[0, V]`），
    `⟨𝓗⟩ = (5/2) kB T`，`Var(𝓗) = (5/2) (kB T)² > 0`，且 `C_p = (5/2) kB > 0`。 -/
theorem idealGas1D_npt_response {m h V₀ p kB T : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T) :
    (idealGas1D m h).meanEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * kB * T ∧
    (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * (kB * T) ^ 2 ∧
    0 < (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p ∧
    (idealGas1D m h).heatCapacityP kB V₀ p T = (5 / 2 : ℝ) * kB ∧
    0 < (idealGas1D m h).heatCapacityP kB V₀ p T :=
  idealGas1D_fluctuation_response_at_temperature hm hh hV₀ hp hkB hT

end NPT
end
