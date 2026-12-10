/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — definitions / 定义模块.

  【中文】本文件给出可逆理想 mass-action 反应网络的形式化定义：
  * 每个反应 `r` 有非负整数反应物/产物化学计量系数 `α_{ir}`、`β_{ir}`；
  * 净化学计量系数 `ν_{ir} = β_{ir} - α_{ir}`（整数）；
  * 正逆速率常数 `k⁺_r, k⁻_r > 0` 与平衡常数比 `K_r = k⁺_r / k⁻_r`；
  * 正浓度向量 `c` 处的细致平衡方程
    `k⁺_r ∏_i c_i^{α_{ir}} = k⁻_r ∏_i c_i^{β_{ir}}`；
  * 整数循环关系 `∑_r λ_r ν_{ir} = 0`（对所有物种 `i`）；
  * Wegscheider 乘积 `∏_r K_r^{λ_r}` 与对数形式 `∑_r λ_r log K_r`。

  这些定义不引入质量作用 ODE 或平衡浓度的求解器；细致平衡以显式
  通量平衡方程的形式作为定理假设。净化学计量直接以共享 kernel 的
  `ChemLean.Kernel.ReactionStoichiometry` 记录，平衡常数比与 kernel 的
  `ChemLean.Kernel.PreEquilibriumApprox.K_eq` 的代数比值一致。

  【English】This file formalises the definitions of a reversible ideal
  mass-action reaction network:
  * each reaction `r` has nonnegative integer reactant/product
    stoichiometric coefficients `α_{ir}`, `β_{ir}`;
  * the net stoichiometric coefficient `ν_{ir} = β_{ir} - α_{ir}` (integer);
  * positive forward/reverse rate constants `k⁺_r, k⁻_r > 0` and the
    equilibrium-constant ratio `K_r = k⁺_r / k⁻_r`;
  * detailed balance at a positive concentration vector `c`,
    `k⁺_r ∏_i c_i^{α_{ir}} = k⁻_r ∏_i c_i^{β_{ir}}`;
  * an integer cycle relation `∑_r λ_r ν_{ir} = 0` (for every species `i`);
  * the Wegscheider product `∏_r K_r^{λ_r}` and logarithmic form
    `∑_r λ_r log K_r`.

  These definitions do not introduce a mass-action ODE or an equilibrium
  concentration solver; detailed balance is an explicit flux-balance
  hypothesis. The net stoichiometry is recorded with the shared kernel
  structure `ChemLean.Kernel.ReactionStoichiometry`, and the
  equilibrium-constant ratio agrees algebraically with the kernel's
  `ChemLean.Kernel.PreEquilibriumApprox.K_eq`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import ChemLean.Kernel.Stoichiometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
open scoped BigOperators
open ChemLean.Kernel

namespace WEG

/-! ### Unit and reference-state conventions / 单位与参考态约定 -/

/-- 【中文】浓度 `c` 的单位约定：数值以 mol/L 解释，参考态为均匀、良好
搅拌的理想溶液；物理陈述要求 `c_i > 0`。

[English] Unit convention for concentration `c`: numerical values are read
in mol/L, with reference to a homogeneous, well-mixed ideal solution; the
physical statements require `c_i > 0`. -/
def concentrationConvention : QuantityConvention :=
  { symbol := "c"
    unit := "mol/L"
    reference := "homogeneous well-mixed ideal solution; positive concentration" }

/-- 【中文】正逆速率常数 `k⁺, k⁻` 的约定：具体单位取决于反应级数，模型
只要求二者为正实数；参考态是理想 mass-action 速率律。

[English] Convention for the forward/reverse rate constants `k⁺, k⁻`: the
concrete unit depends on the reaction order, and the model only requires both
to be positive reals; the reference is the ideal mass-action rate law. -/
def rateConstantConvention : QuantityConvention :=
  { symbol := "k⁺, k⁻"
    unit := "order-dependent rate-constant units"
    reference := "ideal mass-action law" }

/-- 【中文】平衡常数 `K_r = k⁺_r / k⁻_r` 是无量纲比值；其数值只依赖正逆
速率常数，不依赖平衡浓度。

[English] The equilibrium constant `K_r = k⁺_r / k⁻_r` is a dimensionless
ratio; its value depends only on the forward and reverse rate constants, not
on the equilibrium concentration. -/
def equilibriumConstantConvention : QuantityConvention :=
  { symbol := "K"
    unit := "1"
    reference := "dimensionless ratio K = k⁺/k⁻" }

/-! ### Reaction network and stoichiometry / 反应网络与化学计量 -/

/-- 【中文】有限可逆理想 mass-action 反应网络。

`Species` 与 `R` 分别是物种和反应的有限指标类型。`alpha r i` 与
`beta r i` 是反应 `r` 中物种 `i` 的反应物与产物化学计量系数（非负整数）。
`kForward r`、`kReverse r` 是正逆速率常数，并附带严格正性证明。网络本身
不包含 ODE、时间演化或平衡浓度；这些由定理假设显式给出。

[English] A finite reversible ideal mass-action reaction network.

`Species` and `R` are finite index types for species and reactions.
`alpha r i` and `beta r i` are the reactant and product stoichiometric
coefficients (nonnegative integers) of species `i` in reaction `r`.
`kForward r` and `kReverse r` are the forward and reverse rate constants,
with strict positivity proofs. The network itself contains no ODE, time
evolution, or equilibrium concentration; those are supplied explicitly as
theorem hypotheses. -/
structure ReversibleNetwork (Species R : Type*) [Fintype Species] [Fintype R] where
  alpha : R → Species → ℕ
  beta : R → Species → ℕ
  kForward : R → ℝ
  kReverse : R → ℝ
  kForward_pos : ∀ r, 0 < kForward r
  kReverse_pos : ∀ r, 0 < kReverse r

namespace ReversibleNetwork

variable {Species R : Type*} [Fintype Species] [Fintype R]

noncomputable section

/-- 【中文】净化学计量系数 `ν_{ir} = β_{ir} - α_{ir}`，取整数值。

[English] Net stoichiometric coefficient `ν_{ir} = β_{ir} - α_{ir}`, valued
in the integers. -/
def netCoeff (N : ReversibleNetwork Species R) (r : R) (i : Species) : ℤ :=
  (N.beta r i : ℤ) - (N.alpha r i : ℤ)

/-- 【中文】把反应 `r` 的净化学计量系数记录为共享 kernel 结构
`ChemLean.Kernel.ReactionStoichiometry`（反应物为负、产物为正）。

[English] Record the net stoichiometric coefficient of reaction `r` in the
shared kernel structure `ChemLean.Kernel.ReactionStoichiometry` (reactants
negative, products positive). -/
def netStoichiometry (N : ReversibleNetwork Species R) (r : R) :
    ReactionStoichiometry Species where
  coeff i := (N.netCoeff r i : ℝ)
  convention := "IUPAC: reactants negative, products positive; net ν = β − α"

/-- 【中文】以整数指数定义的单体项 `∏_i c_i^{e_i}`。在物理陈述中
`c_i > 0`，因此整数幂与通常的实数幂一致。

[English] Monomial `∏_i c_i^{e_i}` with integer exponents. In the physical
statements `c_i > 0`, so integer powers agree with the usual real powers. -/
def monomial (c : Species → ℝ) (e : Species → ℤ) : ℝ :=
  ∏ i, c i ^ e i

/-- 【中文】反应 `r` 的反应物单体项 `∏_i c_i^{α_{ir}}`。

[English] Reactant monomial of reaction `r`, `∏_i c_i^{α_{ir}}`. -/
def reactantMonomial (N : ReversibleNetwork Species R) (c : Species → ℝ) (r : R) : ℝ :=
  monomial c fun i => (N.alpha r i : ℤ)

/-- 【中文】反应 `r` 的产物单体项 `∏_i c_i^{β_{ir}}`。

[English] Product monomial of reaction `r`, `∏_i c_i^{β_{ir}}`. -/
def productMonomial (N : ReversibleNetwork Species R) (c : Species → ℝ) (r : R) : ℝ :=
  monomial c fun i => (N.beta r i : ℤ)

/-- 【中文】反应 `r` 的净单体项 `∏_i c_i^{ν_{ir}}`。

[English] Net monomial of reaction `r`, `∏_i c_i^{ν_{ir}}`. -/
def netMonomial (N : ReversibleNetwork Species R) (c : Species → ℝ) (r : R) : ℝ :=
  monomial c (N.netCoeff r)

/-- 【中文】平衡常数比 `K_r = k⁺_r / k⁻_r`。

[English] Equilibrium-constant ratio `K_r = k⁺_r / k⁻_r`. -/
def equilibriumConstant (N : ReversibleNetwork Species R) (r : R) : ℝ :=
  N.kForward r / N.kReverse r

/-- 【中文】正浓度向量 `c` 处的细致平衡：对每个反应 `r`，
`k⁺_r ∏_i c_i^{α_{ir}} = k⁻_r ∏_i c_i^{β_{ir}}`。

这是卡片中的通量平衡方程，作为显式谓词；它不声称 `c` 是某个 ODE 的
稳态，只记录该代数平衡条件。

[English] Detailed balance at a positive concentration vector `c`: for every
reaction `r`, `k⁺_r ∏_i c_i^{α_{ir}} = k⁻_r ∏_i c_i^{β_{ir}}`.

This is the card's flux-balance equation as an explicit predicate; it does
not claim that `c` is a steady state of an ODE, only that this algebraic
balance holds. -/
def DetailedBalance (N : ReversibleNetwork Species R) (c : Species → ℝ) : Prop :=
  ∀ r, N.kForward r * N.reactantMonomial c r =
    N.kReverse r * N.productMonomial c r

/-- 【中文】细致平衡的净形式：对每个反应 `r`，
`∏_i c_i^{ν_{ir}} = K_r`。

[English] Net form of detailed balance: for every reaction `r`,
`∏_i c_i^{ν_{ir}} = K_r`. -/
def NetDetailedBalance (N : ReversibleNetwork Species R) (c : Species → ℝ) : Prop :=
  ∀ r, N.netMonomial c r = N.equilibriumConstant r

/-- 【中文】整数循环关系：存在整数系数 `λ_r`，使得对每个物种 `i` 都有
`∑_r λ_r ν_{ir} = 0`。

[English] Integer cycle relation: integer coefficients `λ_r` such that for
every species `i`, `∑_r λ_r ν_{ir} = 0`. -/
def CycleRelation (N : ReversibleNetwork Species R) (lam : R → ℤ) : Prop :=
  ∀ i, ∑ r, lam r * N.netCoeff r i = 0

/-- 【中文】Wegscheider 乘积 `∏_r K_r^{λ_r}`。它只依赖速率常数之比，
不依赖浓度。

[English] Wegscheider product `∏_r K_r^{λ_r}`. It depends only on the
rate-constant ratios, not on concentrations. -/
def wegscheiderProduct (N : ReversibleNetwork Species R) (lam : R → ℤ) : ℝ :=
  ∏ r, N.equilibriumConstant r ^ (lam r)

/-- 【中文】Wegscheider 对数形式 `∑_r λ_r log K_r`，其中 `log` 是自然
对数（与卡片中的 `ln` 相同）。

[English] Wegscheider logarithmic form `∑_r λ_r log K_r`, where `log` is
the natural logarithm (the card's `ln`). -/
def wegscheiderLog (N : ReversibleNetwork Species R) (lam : R → ℤ) : ℝ :=
  ∑ r, (lam r : ℝ) * Real.log (N.equilibriumConstant r)

/-- 【中文】交换每个反应的正逆方向：`α` 与 `β` 互换，`k⁺` 与 `k⁻` 互换。
净化学计量系数变号，平衡常数取倒数。

[English] Reverse every reaction: swap `α` and `β`, and swap `k⁺` and `k⁻`.
Net stoichiometric coefficients change sign and equilibrium constants are
inverted. -/
def reverse (N : ReversibleNetwork Species R) : ReversibleNetwork Species R where
  alpha := N.beta
  beta := N.alpha
  kForward := N.kReverse
  kReverse := N.kForward
  kForward_pos := N.kReverse_pos
  kReverse_pos := N.kForward_pos

end

end ReversibleNetwork

end WEG
