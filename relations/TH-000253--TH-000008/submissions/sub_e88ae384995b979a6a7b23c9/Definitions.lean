/-
  ChemLean relation — TH-000253 (Nonadiabatic Crossing and Funnel Dynamics)
  vs TH-000008 (Landau–Zener Transition).

  Bridge layer / 桥接层.

  [English] The right theory packages the linear-sweep two-level Landau–Zener
  model in the structure `LZ.LandauZenerModel`, with fields `V`, `α`, `hbar`,
  `α_ne` and `hbar_pos`, and defines
  `exponent = 2πV²/(ℏ|α|)`, `diabaticSurvival = exp(-exponent)` and
  `adiabaticSurvival = 1 - diabaticSurvival`.  The left theory defines, for bare
  reals `V`, `hbar`, `alpha`, exactly
  `gammaOf V hbar alpha = 2πV²/(ℏ|α|)`,
  `pdia gamma = exp(-gamma)` and `passageProb gamma = 1 - pdia gamma`, then adds
  the homogeneous Poisson attempt process and the resulting funnel hazard.
  The bridge below reads the left parameters as the right model fields
  (`modelOf`, `gammaOfModel`) and evaluates the left per-attempt probabilities
  on the right model (`pdiaOfModel`, `passageOfModel`).  The algebraic bridge
  premise `bridgePremise` asserts the equality of these per-attempt numbers with
  the right-hand survival probabilities; it is proved, not assumed.

  [中文] 右工件把线性扫掠二能级 Landau–Zener 模型封装为结构
  `LZ.LandauZenerModel`，字段为 `V`、`α`、`hbar`、`α_ne`、`hbar_pos`，并定义
  `exponent = 2πV²/(ℏ|α|)`、`diabaticSurvival = exp(-exponent)`、
  `adiabaticSurvival = 1 - diabaticSurvival`。左工件对裸实数 `V`、`hbar`、
  `alpha` 定义完全相同的 `gammaOf V hbar alpha = 2πV²/(ℏ|α|)`、
  `pdia gamma = exp(-gamma)`、`passageProb gamma = 1 - pdia gamma`，再叠加齐次
  Poisson 尝试过程与由此得到的漏斗风险率。下方桥把左参数读作右模型字段
  （`modelOf`、`gammaOfModel`），并在右模型上求值左工件每次尝试的概率
  （`pdiaOfModel`、`passageOfModel`）。代数桥前提 `bridgePremise` 断言这些
  每次尝试的概率数值等于右工件的存活概率；它在 Lean 中被证明，而非作为假设保留。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- **Symbol mapping (parameters).**  View a left-hand parameter triple
`(V, hbar, alpha)` with `|alpha| > 0` and `0 < hbar` as the right-hand structure
`LZ.LandauZenerModel`.  This is the definitional dictionary
`V ↦ V`, `alpha ↦ α`, `hbar ↦ hbar`.

  **符号映射（参数）。** 把左工件参数组 `(V, hbar, alpha)`（满足
  `|alpha| > 0` 与 `0 < hbar`）看作右工件结构 `LZ.LandauZenerModel`。这是定义性
  字典 `V ↦ V`、`alpha ↦ α`、`hbar ↦ hbar`。 -/
def modelOf (V hbar alpha : ℝ) (halpha : |alpha| > 0) (hhbar : 0 < hbar) :
    LZ.LandauZenerModel :=
  { V := V
    α := alpha
    hbar := hbar
    α_ne := abs_pos.mp halpha
    hbar_pos := hhbar }

/-- **Symbol mapping (exponent).**  The left Landau–Zener exponent evaluated on
the right-hand model `M`.

  **符号映射（指数）。** 在右工件模型 `M` 上求值的左工件 Landau–Zener 指数。 -/
def gammaOfModel (M : LZ.LandauZenerModel) : ℝ :=
  AIEDYN.gammaOf M.V M.hbar M.α

/-- **Symbol mapping (diabatic probability).**  The left per-attempt
reference-diabatic probability evaluated on the right-hand model `M`.

  **符号映射（透热概率）。** 在右工件模型 `M` 上求值的左工件每次尝试参考透热概率。 -/
def pdiaOfModel (M : LZ.LandauZenerModel) : ℝ :=
  AIEDYN.pdia (gammaOfModel M)

/-- **Symbol mapping (passage/adiabatic probability).**  The left per-attempt
selected funnel-passage probability evaluated on the right-hand model `M`.

  **符号映射（通过/绝热概率）。** 在右工件模型 `M` 上求值的左工件每次尝试选定
  漏斗通过概率。 -/
def passageOfModel (M : LZ.LandauZenerModel) : ℝ :=
  AIEDYN.passageProb (gammaOfModel M)

/-- **Symbol mapping (funnel hazard).**  The left effective funnel hazard at
attempt rate `ν`, evaluated on the right-hand model `M`.

  **符号映射（漏斗风险率）。** 在右工件模型 `M` 上、尝试速率 `ν` 下求值的左工件
  有效漏斗风险率。 -/
def hazardOfModel (M : LZ.LandauZenerModel) (ν : ℝ) : ℝ :=
  AIEDYN.funnelHazard ν (gammaOfModel M)

/-- **Symbol mapping (mean first-passage time).**  The left mean first-passage
time at attempt rate `ν`, evaluated on the right-hand model `M`.

  **符号映射（平均首次通过时间）。** 在右工件模型 `M` 上、尝试速率 `ν` 下求值的
  左工件平均首次通过时间。 -/
def meanTimeOfModel (M : LZ.LandauZenerModel) (ν : ℝ) : ℝ :=
  AIEDYN.meanFirstPassageTime ν (gammaOfModel M)

/-- **Symbol mapping (continuous survival).**  The left continuous survival
function at attempt rate `ν`, evaluated on the right-hand model `M`.

  **符号映射（连续生存函数）。** 在右工件模型 `M` 上、尝试速率 `ν` 下求值的左工件
  连续生存函数。 -/
def survivalTimeOfModel (M : LZ.LandauZenerModel) (ν t : ℝ) : ℝ :=
  AIEDYN.survivalTime ν (gammaOfModel M) t

/-- **Symbol mapping (discrete survival).**  The left no-passage probability
after `n` independent attempts, evaluated on the right-hand model `M`.

  **符号映射（离散生存）。** 在右工件模型 `M` 上求值的左工件 `n` 次独立尝试后
  未通过概率。 -/
def survivalAfterOfModel (M : LZ.LandauZenerModel) (n : ℕ) : ℝ :=
  AIEDYN.survivalAfter (gammaOfModel M) n

/-- **Symbol mapping (mean attempts).**  The left mean number of attempts to
first passage, evaluated on the right-hand model `M`.

  **符号映射（平均尝试次数）。** 在右工件模型 `M` 上求值的左工件首次通过所需平均
  尝试次数。 -/
def meanAttemptsOfModel (M : LZ.LandauZenerModel) : ℝ :=
  AIEDYN.meanAttempts (gammaOfModel M)

/-- **Bridge premise (probability dictionary).**  On the right-hand model `M`, the
left per-attempt reference-diabatic probability equals the right-hand diabatic
survival probability, and the left per-attempt selected passage probability
equals the right-hand adiabatic survival probability.

  **桥前提（概率字典）。** 在右工件模型 `M` 上，左工件每次尝试的参考透热概率等于
  右工件透热存活概率，左工件每次尝试的选定通过概率等于右工件绝热存活概率。 -/
def bridgePremise (M : LZ.LandauZenerModel) : Prop :=
  pdiaOfModel M = M.diabaticSurvival ∧
    passageOfModel M = M.adiabaticSurvival


/-- **Slope-change helper.**  Replace the sweep slope of a right-hand model by
`a ≠ 0`, keeping the coupling and `hbar`.  Used to transfer the right-hand sweep
monotonicity to the left-hand funnel hazard.

  **斜率替换辅助。** 在保持耦合与 `hbar` 不变的情况下，把右工件的扫掠斜率替换为
  `a ≠ 0`。用于把右工件的扫掠单调性传递到左工件的漏斗风险率。 -/
def withSlope (M : LZ.LandauZenerModel) (a : ℝ) (ha : a ≠ 0) :
    LZ.LandauZenerModel :=
  { M with α := a, α_ne := ha }

end

end ChemRelation
