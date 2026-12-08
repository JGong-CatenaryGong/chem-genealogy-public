/-
  TH-000102 — Manley–Rowe 光子通量关系
  TH-000102 — Manley–Rowe photon-flux relations

  `Definitions.lean`：载体与定义。 / Carriers and definitions.

  理论要点（据 Theory Card 中文表述）：共线、无损和频过程满足 `ω₃ = ω₁ + ω₂`；
  光子通量定义为 `Φ_j = I_j / (ℏ ω_j)`，采用共同作用面积；约定波 1、2 被消耗、波 3 被产生时
  耦合波关系为 `dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`，故 `Φ₁+Φ₃`、`Φ₂+Φ₃`、`Φ₁-Φ₂` 是传播不变量；
  再结合 `ω₃ = ω₁ + ω₂` 才得到 `d(I₁+I₂+I₃)/dz = 0`。

  Key points: collinear lossless SFG with `ω₃ = ω₁ + ω₂`; photon fluxes `Φ_j = I_j/(ℏ ω_j)`
  under a common interaction area; with waves 1, 2 depleted and wave 3 generated the
  coupled-wave relations read `dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`, so `Φ₁+Φ₃`, `Φ₂+Φ₃`, `Φ₁-Φ₂`
  are propagation invariants; only together with `ω₃ = ω₁ + ω₂` does this give
  `d(I₁+I₂+I₃)/dz = 0`.
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

namespace MANLEY

open ChemLean.Kernel

/-! ## ① 光子通量与光强 / Photon flux and intensity -/

/-- 光子通量 `Φ = I / (ℏ ω)`：共同作用面积下，光强除以单光子能量。
    Photon flux `Φ = I / (ℏ ω)`: intensity divided by the photon energy, for a common
    interaction area. -/
def photonFlux (hbar omega I : ℝ) : ℝ := I / (hbar * omega)

/-- 由光子通量回收光强 `I = ℏ ω Φ`。 / Coherent intensity `I = ℏ ω Φ` recovered from a flux. -/
def intensity (hbar omega Phi : ℝ) : ℝ := hbar * omega * Phi

/-- 传播剖面：物理量作为传播坐标 `z` 的函数。 / A propagation profile: a quantity as a function of `z`. -/
abbrev Profile : Type := ℝ → ℝ

/-! ## ② 不变量组合与总光强 / Invariant combinations and the total intensity -/

/-- Manley–Rowe 不变量 `Φ₁ + Φ₃`。 / The Manley–Rowe invariant `Φ₁ + Φ₃`. -/
def invSumF (P Q : Profile) : Profile := fun z => P z + Q z

/-- Manley–Rowe 不变量 `Φ₁ - Φ₂`。 / The Manley–Rowe invariant `Φ₁ - Φ₂`. -/
def invDiffF (P Q : Profile) : Profile := fun z => P z - Q z

/-- 由光子通量剖面给出的光强剖面 `z ↦ ℏ ω Φ(z)`。
    The intensity profile `z ↦ ℏ ω Φ(z)` carried by a photon-flux profile. -/
def weighted (hbar omega : ℝ) (P : Profile) : Profile := fun z => hbar * omega * P z

/-- 总光强 `I₁ + I₂ + I₃`。 / The total intensity `I₁ + I₂ + I₃` of the three waves. -/
def totalIntensity (hbar w1 w2 w3 : ℝ) (P1 P2 P3 : Profile) : Profile :=
  fun z => weighted hbar w1 P1 z + weighted hbar w2 P2 z + weighted hbar w3 P3 z

/-! ## ③ 离散光子记账 / Discrete photon bookkeeping -/

/-- 一次包含 `k` 个事件的转换：每个泵浦各湮灭 `k` 个光子，和频波产生 `k` 个光子。
    One conversion of `k` events: each pump loses `k` photons, the sum-frequency wave gains `k`.

    返回 `(n₁ − k, n₂ − k, n₃ + k)`，用 `ℤ` 以免截断减法丢掉“消耗”这一方向。
    Returns `(n₁ − k, n₂ − k, n₃ + k)`; `ℤ` is used so that depletion is not truncated. -/
def cascade (k n1 n2 n3 : ℤ) : ℤ × ℤ × ℤ := (n1 - k, n2 - k, n3 + k)

/-- 三波的光子数能量（以 `ℏ` 为单位）：`ω₁n₁ + ω₂n₂ + ω₃n₃`。
    Photon-number energy of the three waves in units of `ℏ`: `ω₁n₁ + ω₂n₂ + ω₃n₃`. -/
def quantumEnergy (w1 w2 w3 : ℝ) (n1 n2 n3 : ℤ) : ℝ :=
  w1 * (n1 : ℝ) + w2 * (n2 : ℝ) + w3 * (n3 : ℝ)

/-! ## ④ 量纲 / Dimensions -/

/-- 光强的量纲：功率除以面积，`M L² T⁻³ / L² = M T⁻³`。
    Dimension of an intensity, power per unit area: `M L² T⁻³ / L² = M T⁻³`. -/
def intensityDim : Dimension := { M := 1, T := -3 }

/-- 光子通量的量纲 `I / (ℏ ω)`：`M T⁻³ − (L²M T⁻¹ + T⁻¹) = L⁻²T⁻¹`，即“每面积每秒的粒子数”。
    Dimension of a photon flux `I / (ℏ ω)`: one over area times time. -/
def photonFluxDim : Dimension := intensityDim - (Dimension.action + Dimension.frequency)

/-! ## ⑤ 单位约定 / Unit conventions -/

/-- 能量单位与零点约定。 / Energy unit and reference zero. -/
def energyConvention : QuantityConvention :=
  { symbol := "E", unit := "J",
    reference := "coherent SI joule; energy written as ℏ·(angular frequency)" }

/-- 光子通量的单位与参考约定。 / Unit and reference convention of the photon flux. -/
def fluxConvention : QuantityConvention :=
  { symbol := "Φ", unit := "1/(m^2 s)",
    reference := "common interaction area; one photon carries ℏω" }

end MANLEY

end
