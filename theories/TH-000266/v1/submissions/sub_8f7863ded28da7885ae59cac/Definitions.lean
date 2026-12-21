import ChemLean.Kernel.StatMech
import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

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
