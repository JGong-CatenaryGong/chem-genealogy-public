import ChemLean.Kernel.Stoichiometry
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast

namespace Carothers

open ChemLean.Kernel

noncomputable section

/-! ## 逐步聚合的物种与计量式
Species and stoichiometry of step-growth polymerization. -/

/-- 官能团种类：`deficient` 为初始不足（限量）的 A 官能团，`excess` 为过量的 B 官能团。
Kinds of functional groups: `deficient` is the initially deficient (limiting) A group,
`excess` is the excess B group. -/
inductive GroupKind
  | deficient
  | excess
  deriving DecidableEq, Repr

/-- 缩合成键反应 A + B → A–B 按官能团计的计量式：每个反应事件各消耗一个不足官能团与一个过量官能团，
故两者的计量系数都是 -1。
Stoichiometry of the condensation event A + B → A–B counted in functional groups: each event
consumes one deficient and one excess group, so both coefficients equal -1. -/
def condensationStoichiometry : ReactionStoichiometry GroupKind where
  coeff := fun _ => -1
  convention := "per bond: one deficient and one excess functional group are consumed (coeff -1 each)"

/-- 初始官能团数量：每个 AA 型单体带两个 A 官能团，每个 BB 型单体带两个 B 官能团。
Initial number of functional groups: each AA-type monomer carries two A groups and each
BB-type monomer carries two B groups. -/
def initialGroups (NA NB : ℝ) : GroupKind → ℝ
  | GroupKind.deficient => 2 * NA
  | GroupKind.excess => 2 * NB

/-- 反应进度 `ξ` 下剩余官能团数量，直接复用 kernel 的 `ReactionStoichiometry.amountAt`。
Remaining functional groups at extent of reaction `ξ`, reusing the kernel operation
`ReactionStoichiometry.amountAt` directly. -/
def groupsLeft (NA NB ξ : ℝ) (g : GroupKind) : ℝ :=
  condensationStoichiometry.amountAt (initialGroups NA NB) ξ g

/-- 由反应进度定义的限量官能团转化率 $p=\xi/(2N_A)$。
Limiting-group conversion defined from the extent of reaction, $p=\xi/(2N_A)$. -/
def conversionOfExtent (NA ξ : ℝ) : ℝ := ξ / (2 * NA)

/-- 由转化率给出的反应进度 $\xi=2N_Ap$。
Extent of reaction expressed through the conversion, $\xi=2N_Ap$. -/
def extentOfConversion (NA p : ℝ) : ℝ := 2 * NA * p

/-- 链数：每个新生成的键把两个分子并成一个，故链数等于初始分子数减去成键数 `ξ`。
Number of chains: each new bond merges two molecules into one, so the chain count equals the
initial molecule count minus the number of bonds `ξ`. -/
def chainCount (NA NB ξ : ℝ) : ℝ := NA + NB - ξ

/-- 数均聚合度：总重复单元数 `N_A + N_B` 除以链数。
Number-average degree of polymerization: total repeat units `N_A + N_B` divided by the chain count. -/
def numberAverageDP (NA NB ξ : ℝ) : ℝ := (NA + NB) / chainCount NA NB ξ

/-- 初始不足官能团与过量官能团之比 $r=N_A/N_B$（$0<r\le1$）。
Initial ratio of deficient to excess functional groups, $r=N_A/N_B$ with $0<r\le1$. -/
def stoichRatio (NA NB : ℝ) : ℝ := NA / NB

/-- Carothers 方程右端 $X_n=\dfrac{1+r}{1+r-2rp}$。
Right-hand side of the Carothers equation, $X_n=\dfrac{1+r}{1+r-2rp}$. -/
def carothersDP (r p : ℝ) : ℝ := (1 + r) / (1 + r - 2 * r * p)

/-! ## Flory 链长分布
The Flory chain-length distribution. -/

/-- 长度 `n+1` 的链的数均分数 $(1-p)p^n$（理想逐步聚合，等活性）。
Number fraction of chains with `n+1` repeat units, $(1-p)p^n$, for ideal equal-reactivity
step-growth polymerization. -/
def floryNumberFraction (p : ℝ) (n : ℕ) : ℝ := (1 - p) * p ^ n

/-- 长度 `n+1` 的链的重量分数 $(n+1)(1-p)^2p^n$：重量分数与链长成正比。
Weight fraction of chains with `n+1` repeat units, $(n+1)(1-p)^2p^n$: the weight fraction is
proportional to the chain length. -/
def floryWeightFraction (p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * ((1 - p) ^ 2 * p ^ n)

/-- 由 Flory 数均分布给出的一阶矩 $X_n=\sum_{n\ge0}(n+1)(1-p)p^n$。
First moment of the Flory number distribution, $X_n=\sum_{n\ge0}(n+1)(1-p)p^n$. -/
def floryNumberAverage (p : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * floryNumberFraction p n

/-- 由 Flory 重量分布给出的一阶矩 $X_w=\sum_{n\ge0}(n+1)^2(1-p)^2p^n$。
First moment of the Flory weight distribution, $X_w=\sum_{n\ge0}(n+1)^2(1-p)^2p^n$. -/
def floryWeightAverage (p : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * floryWeightFraction p n

/-- 分散度 $X_w/X_n$（理想逐步聚合的多分散指数）。
Dispersity $X_w/X_n$, the polydispersity index of ideal step-growth polymerization. -/
def dispersity (p : ℝ) : ℝ := floryWeightAverage p / floryNumberAverage p

/-! ## 约定
Conventions shared with the kernel. -/

/-- 聚合度的量纲约定：按链计的重复单元个数，无量纲。
Dimensional convention of the degree of polymerization: repeat units counted per chain,
dimensionless. -/
def dpConvention : QuantityConvention where
  symbol := "X_n"
  unit := "1"
  reference := "repeat units per chain; dimensionless, no molar-mass standard"

/-- 分散度的量纲约定：两个同量纲量之比，无量纲。
Dimensional convention of the dispersity: a ratio of two quantities of the same dimension,
dimensionless. -/
def dispersityConvention : QuantityConvention where
  symbol := "X_w/X_n"
  unit := "1"
  reference := "ratio of weight-average to number-average degree of polymerization"

end

end Carothers
