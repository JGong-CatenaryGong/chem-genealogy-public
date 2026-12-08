/-
  Freely Rotating Chain — definitions (TH-000133).

  【中文】本文件给出自由旋转链（freely rotating chain, FRC）的模型定义。
  模型对象是一条含 `N` 个长度为 `b` 的有向键矢的链；相邻有向键矢之间的
  夹角为 `θ`，其余弦记为 `μ = cos θ`。卡片的核心假设是自由扭转使键取向
  关联函数为
  `⟨b_i · b_j⟩ = b² μ^{|i-j|}`；
  该假设在 `bondCorrelation` 中被显式参数化，并在 `Theory.lean` 的
  `frc_endToEnd_of_correlation` 中与任意具体关联函数连接。

  端到端均方距离由双重求和
  `endToEndVariance N b μ = ∑_{i<N} ∑_{j<N} b² μ^{|i-j|}`
  给出；`orientationPairSum` 是去掉 `b²` 后的纯取向求和。
  `weightedCorrelationSum` 是卡片中的有限链求和
  `∑_{k=1}^{N-1}(N-k) μ^k`。
  特征比 `characteristicRatio N b μ` 是 `⟨R_N²⟩/(N b²)`，
  极限特征比为 `limitingCharacteristicRatio μ = (1+μ)/(1-μ)`。

  【English】This file defines the freely rotating chain (FRC) model.
  The chain has `N` oriented bonds of length `b`; the angle between successive
  oriented bonds is `θ`, with cosine `μ = cos θ`.  The card's core assumption
  is that free torsions give the bond-orientation correlation
  `⟨b_i · b_j⟩ = b² μ^{|i-j|}`;
  this hypothesis is parameterised explicitly in `bondCorrelation` and is
  connected to an arbitrary concrete correlation function by
  `frc_endToEnd_of_correlation` in `Theory.lean`.

  The mean-square end-to-end distance is the double sum
  `endToEndVariance N b μ = ∑_{i<N} ∑_{j<N} b² μ^{|i-j|}`;
  `orientationPairSum` is the purely orientational sum without `b²`.
  `weightedCorrelationSum` is the card's finite-chain sum
  `∑_{k=1}^{N-1}(N-k) μ^k`.
  The characteristic ratio `characteristicRatio N b μ` is
  `⟨R_N²⟩/(N b²)`, and the limiting characteristic ratio is
  `limitingCharacteristicRatio μ = (1+μ)/(1-μ)`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Finset
open scoped BigOperators

namespace FRC

/-! ### Unit and reference-state conventions / 单位与参考态约定 -/

/-- 【中文】键长 `b` 的单位约定：数值以米（相干 SI 长度单位）解释。

[English] Unit convention for the bond length `b`: the numerical value is
interpreted in metres (the coherent SI length unit). -/
def bondLengthConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "b", unit := "m", reference := "coherent SI length" }

/-- 【中文】键角余弦 `μ` 的单位约定：无量纲，取相邻有向键矢夹角的余弦，
而非其补角的余弦。

[English] Unit convention for the bond-angle cosine `μ`: dimensionless, the
cosine of the angle between successive *oriented* bond vectors, not the
cosine of its supplement. -/
def angleCosineConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "μ", unit := "1", reference := "cos θ, θ the angle between successive oriented bonds" }

/-- 【中文】特征比 `C_N` 的单位约定：无量纲比值。

[English] Unit convention for the characteristic ratio `C_N`: a dimensionless
ratio. -/
def characteristicRatioConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "C_N", unit := "1", reference := "dimensionless ratio ⟨R_N²⟩/(N b²)" }

/-! ### Bond geometry / 键几何 -/

/-- 【中文】相邻有向键矢夹角的余弦 `μ = cos θ`。定义保留角度 `θ` 的原始
含义：它是相邻有向键矢之间的夹角，不是其补角。

[English] Cosine `μ = cos θ` of the angle between successive oriented bond
vectors.  The definition keeps the original meaning of `θ`: the angle between
successive oriented bonds, not its supplement. -/
noncomputable def bondAngleCosine (θ : ℝ) : ℝ := Real.cos θ

/-- 【中文】补角恒等式：若把卡片中的夹角换成补角 `π - θ`，其余弦变号。
这固定了“θ 而非其补角”的符号约定。

[English] Supplement identity: replacing the card's angle by its supplement
`π - θ` flips the sign of the cosine.  This fixes the convention “θ rather
than its supplement”. -/
theorem bondAngleCosine_supplement (θ : ℝ) :
    bondAngleCosine (Real.pi - θ) = -bondAngleCosine θ := by
  simp [bondAngleCosine, Real.cos_pi_sub]

/-- 【中文】对 `0 < θ < π`，有 `|cos θ| < 1`，因此卡片要求的 `|μ| < 1`
排除了两键完全平行（`θ = 0`）与完全反平行（`θ = π`）的退化情形。

[English] For `0 < θ < π` one has `|cos θ| < 1`, so the card's condition
`|μ| < 1` excludes the degenerate cases of parallel (`θ = 0`) and
antiparallel (`θ = π`) successive bonds. -/
theorem bondAngleCosine_abs_lt_one (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    |bondAngleCosine θ| < 1 := by
  rw [abs_lt]
  constructor
  · have hlt : Real.cos Real.pi < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    rw [Real.cos_pi] at hlt
    exact hlt
  · have hlt : Real.cos θ < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    rw [Real.cos_zero] at hlt
    exact hlt

/-- 【中文】每个满足 `|μ| < 1` 的实数都可写成某个 `0 < θ < π` 的余弦：
取 `θ = arccos μ`。这把主定理中的 `μ` 参数与卡片的角度参数 `θ` 连接起来。

[English] Every real `μ` with `|μ| < 1` is the cosine of some `0 < θ < π`:
take `θ = arccos μ`.  This connects the `μ` parameter of the main theorem with
the card's angle parameter `θ`. -/
theorem exists_angle_of_abs_lt_one (μ : ℝ) (hμ : |μ| < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ bondAngleCosine θ = μ := by
  have h := abs_lt.mp hμ
  refine ⟨Real.arccos μ, ?_, ?_, ?_⟩
  · rw [Real.arccos_pos]
    exact h.2
  · rw [Real.arccos_lt_pi]
    exact h.1
  · exact Real.cos_arccos h.1.le h.2.le

/-! ### Correlation model / 关联模型 -/

/-- 【中文】自由旋转链的键取向关联函数
`bondCorrelation b μ i j = b² μ^{|i-j|}`。
这是卡片对 `⟨b_i · b_j⟩` 的显式模型；`|i-j|` 用自然数距离 `Nat.dist`。

[English] Bond-orientation correlation function of the freely rotating chain,
`bondCorrelation b μ i j = b² μ^{|i-j|}`.  This is the card's explicit model
for `⟨b_i · b_j⟩`; `|i-j|` is the natural-number distance `Nat.dist`. -/
noncomputable def bondCorrelation (b μ : ℝ) (i j : ℕ) : ℝ :=
  b ^ 2 * μ ^ Nat.dist i j

/-- 【中文】任意关联矩阵的端到端均方距离双重求和
`∑_{i<N} ∑_{j<N} corr i j`。它把“先取系综平均再展开 `|R_N|²`”这一步
保留为显式的求和接口；`frc_endToEnd_of_correlation` 说明当
`corr i j = b² μ^{|i-j|}` 时它等于 `endToEndVariance`。

[English] Double-sum mean-square end-to-end distance for an arbitrary
correlation matrix, `∑_{i<N} ∑_{j<N} corr i j`.  It keeps the step
“take the ensemble average after expanding `|R_N|²`” as an explicit summation
interface; `frc_endToEnd_of_correlation` shows that it equals
`endToEndVariance` when `corr i j = b² μ^{|i-j|}`. -/
noncomputable def endToEndVarianceOfCorrelation (N : ℕ) (corr : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, corr i j

/-- 【中文】自由旋转链的端到端均方距离
`⟨R_N²⟩ = ∑_{i<N} ∑_{j<N} b² μ^{|i-j|}`。

[English] Mean-square end-to-end distance of the freely rotating chain,
`⟨R_N²⟩ = ∑_{i<N} ∑_{j<N} b² μ^{|i-j|}`. -/
noncomputable def endToEndVariance (N : ℕ) (b μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, bondCorrelation b μ i j

/-- 【中文】纯取向双重求和 `∑_{i<N} ∑_{j<N} μ^{|i-j|}`，
即 `endToEndVariance N b μ / b²` 的取向部分。

[English] Purely orientational double sum
`∑_{i<N} ∑_{j<N} μ^{|i-j|}`, the orientational part of
`endToEndVariance N b μ / b²`. -/
noncomputable def orientationPairSum (N : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, μ ^ Nat.dist i j

/-- 【中文】卡片中的有限链关联求和
`weightedCorrelationSum N μ = ∑_{k=1}^{N-1}(N-k) μ^k`。
实现为 `∑_{k=0}^{N-2}(N-1-k) μ^{k+1}`，与卡片逐项相同。

[English] The card's finite-chain correlation sum
`weightedCorrelationSum N μ = ∑_{k=1}^{N-1}(N-k) μ^k`.
It is implemented as `∑_{k=0}^{N-2}(N-1-k) μ^{k+1}`, term-by-term the same
as the card. -/
noncomputable def weightedCorrelationSum (N : ℕ) (μ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N - 1), ((N - (k + 1) : ℕ) : ℝ) * μ ^ (k + 1)

/-! ### Characteristic ratio / 特征比 -/

/-- 【中文】特征比 `C_N = ⟨R_N²⟩/(N b²)`。采用 Lean 的全函数除法；
在 `N = 0` 或 `b = 0` 时分母为零、表达式取值为 `0`，所有物理陈述都显式
要求 `N ≥ 1` 与 `b ≠ 0`。

[English] Characteristic ratio `C_N = ⟨R_N²⟩/(N b²)`.  Lean's total division
is used; at `N = 0` or `b = 0` the denominator vanishes and the expression
evaluates to `0`.  All physical statements explicitly require `N ≥ 1` and
`b ≠ 0`. -/
noncomputable def characteristicRatio (N : ℕ) (b μ : ℝ) : ℝ :=
  endToEndVariance N b μ / ((N : ℝ) * b ^ 2)

/-- 【中文】卡片给出的特征比显式公式
`C_N = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`。

[English] The card's explicit characteristic-ratio formula
`C_N = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`. -/
noncomputable def characteristicRatioFormula (N : ℕ) (μ : ℝ) : ℝ :=
  (1 + μ) / (1 - μ) - 2 * μ * (1 - μ ^ N) / ((N : ℝ) * (1 - μ) ^ 2)

/-- 【中文】极限特征比 `C_∞ = (1+μ)/(1-μ)`，仅由键角余弦决定。

[English] Limiting characteristic ratio `C_∞ = (1+μ)/(1-μ)`, determined
solely by the bond-angle cosine. -/
noncomputable def limitingCharacteristicRatio (μ : ℝ) : ℝ :=
  (1 + μ) / (1 - μ)

end FRC
