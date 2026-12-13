/-
MORSE：Morse 振子能谱与非谐性能级间距。
MORSE: Morse oscillator energy spectrum and anharmonic level spacing.

本文件只放定义：Morse 势、谐振角频率、两种能量显示、非谐性常数、参数 λ、能级间距与束缚态指标集，
以及来自共享 kernel 的量纲/单位约定。
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- Morse 势 `V(r) = D_e (1 - e^{-a (r - r_e)})^2`，`r > 0`。 -/
def morsePotential (De a re : ℝ) (r : ℝ) : ℝ :=
  De * (1 - Real.exp (-(a * (r - re)))) ^ 2

/-- 谐振角频率 `ω₀ = a √(2 D_e / μ)`，单位 `s⁻¹`。 -/
def omega0 (De a mu : ℝ) : ℝ := a * Real.sqrt (2 * De / mu)

/-- Planck 常量 `h = 2 π ħ`。 -/
def planckConstant (hbar : ℝ) : ℝ := 2 * Real.pi * hbar

/-- 谐振动频率 `ν₀ = ω₀ / (2 π)`，单位 Hz。 -/
def nu0 (omega : ℝ) : ℝ := omega / (2 * Real.pi)

/-- 无量纲非谐性常数 `x_e = ħ ω₀ / (4 D_e)`。 -/
def anharmonicity (hbar omega De : ℝ) : ℝ := hbar * omega / (4 * De)

/-- 相对势阱最低点的束缚能级，`ħ ω₀` 形式：
`ε_v = ħω₀(v + 1/2) - (ħω₀(v + 1/2))² / (4 D_e)`。 -/
def epsMorse (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  hbar * omega * ((v : ℝ) + 1 / 2) - (hbar * omega * ((v : ℝ) + 1 / 2)) ^ 2 / (4 * De)

/-- 同一能级的 `h ν₀` 形式：
`ε_v = hν₀(v + 1/2) - hν₀ x_e (v + 1/2)²`。 -/
def epsPlanck (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  planckConstant hbar * nu0 omega * ((v : ℝ) + 1 / 2)
    - planckConstant hbar * nu0 omega * anharmonicity hbar omega De * ((v : ℝ) + 1 / 2) ^ 2

/-- 参数 `λ = √(2 μ D_e) / (a ħ)`。 -/
def lambdaParam (mu De a hbar : ℝ) : ℝ :=
  Real.sqrt (2 * mu * De) / (a * hbar)

/-- 相邻束缚能级的间距 `ε_{v+1} - ε_v = ħω₀ (1 - 2 x_e (v + 1))`。 -/
def spacing (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  hbar * omega * (1 - 2 * anharmonicity hbar omega De * ((v : ℝ) + 1))

/-- 束缚振动能级的指标集：`v + 1/2 < λ`。 -/
def boundSet (lam : ℝ) : Set ℕ := {v | (v : ℝ) + 1 / 2 < lam}

/-- 能量量纲 `M L² T⁻²`。 -/
def energyDimension : Dimension :=
  Dimension.mass + Dimension.pow Dimension.length (2 : ℤ) + Dimension.pow Dimension.time (-2)

/-- 角频率量纲 `T⁻¹`。 -/
def angularFrequencyDimension : Dimension := Dimension.pow Dimension.time (-1)

/-- 扩散/无能量单位的约定：能级以焦耳计。 -/
def energyConvention : QuantityConvention :=
  { symbol := "ε", unit := "J", reference := "potential minimum" }

/-- 角频率约定，单位 `s⁻¹`。 -/
def frequencyConvention : QuantityConvention :=
  { symbol := "ω0", unit := "s^-1", reference := "harmonic expansion at r_e" }

/-- 非谐性常数约定，无量纲。 -/
def anharmonicityConvention : QuantityConvention :=
  { symbol := "x_e", unit := "dimensionless", reference := "Morse anharmonicity" }

end
