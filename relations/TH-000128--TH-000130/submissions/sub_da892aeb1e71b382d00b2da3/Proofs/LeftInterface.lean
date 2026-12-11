/-
  Relation artifact — LEFT interface copy.
  Source: theory_no TH-000128 ("Wegscheider Cycle Conditions for Detailed
  Balance"), version 1, submission_id sub_7d9f4422b47da4715b90e53a.

  Declarations are copied verbatim from the accepted formalization
  (Definitions.lean + Proofs/Algebra.lean + Proofs/CycleStructure.lean +
  Statements.lean + Proofs/Examples.lean).  Only the import block has been
  hoisted to the top of this file, as required by the fixed relation layout;
  module boundaries are marked with `/-! ## ---- ... ---- -/` comments.
  Declaration names, statements and namespaces are unchanged.  Namespace: `WEG`.
-/
import ChemLean.Kernel.Stoichiometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! ## ---- begin source module Definitions.lean ---- -/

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

/-! ## ---- end source module Definitions.lean ---- -/

/-! ## ---- begin source module Proofs/Algebra.lean ---- -/

/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — algebraic proofs / 代数证明模块.

  【中文】本模块证明与具体网络无关的代数恒等式：
  * 正数的有限整数幂之积等于指数和的幂；
  * 产物单体项分解为反应物单体项与净单体项之积；
  * 正浓度的反应物单体项为正，平衡常数比为正；
  * 细致平衡的通量形式与净形式 `∏ c_i^{ν_{ir}} = K_r` 等价；
  * 正数上的对数-乘积等价：`∑ λ_r log K_r = 0 ↔ ∏ K_r^{λ_r} = 1`。

  【English】This module proves algebraic identities independent of any
  concrete network:
  * a finite product of integer powers of a positive number equals the
    power of the exponent sum;
  * the product monomial factors into the reactant monomial times the net
    monomial;
  * reactant monomials at positive concentrations and equilibrium-constant
    ratios are positive;
  * the flux form of detailed balance is equivalent to the net form
    `∏ c_i^{ν_{ir}} = K_r`;
  * the logarithm-product equivalence for positive numbers,
    `∑ λ_r log K_r = 0 ↔ ∏ K_r^{λ_r} = 1`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/

open Finset
open scoped BigOperators
open ChemLean.Kernel

namespace WEG

/-- 【中文】若 `a ≠ 0`，则 `∏_i a^{n_i} = a^{∑_i n_i}`（整数指数）。

[English] If `a ≠ 0`, then `∏_i a^{n_i} = a^{∑_i n_i}` for integer
exponents. -/
lemma prod_zpow_eq_zpow_sum {ι : Type*} [Fintype ι] (a : ℝ) (ha : a ≠ 0)
    (n : ι → ℤ) : ∏ i, a ^ n i = a ^ (∑ i, n i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, ← zpow_add₀ ha]

namespace ReversibleNetwork

variable {Species R : Type*} [Fintype Species] [Fintype R]

/-- 【中文】净化学计量记录与 kernel 的 `ReactionStoichiometry.coeff` 逐项
一致。

[English] The recorded net stoichiometry agrees term by term with the
kernel's `ReactionStoichiometry.coeff`. -/
theorem netStoichiometry_coeff (N : ReversibleNetwork Species R) (r : R)
    (i : Species) : (N.netStoichiometry r).coeff i = (N.netCoeff r i : ℝ) := rfl

/-- 【中文】平衡常数比与 kernel 的 `PreEquilibriumApprox.K_eq` 一致；这里只
复用一个正逆速率对的代数比值，不假设预平衡近似。

[English] The equilibrium-constant ratio agrees with the kernel's
`PreEquilibriumApprox.K_eq`; this only reuses the algebraic ratio of a
forward/reverse rate pair and does not assume a pre-equilibrium
approximation. -/
theorem equilibriumConstant_eq_preEquilibrium_K_eq
    (N : ReversibleNetwork Species R) (r : R) :
    N.equilibriumConstant r =
      (PreEquilibriumApprox.mk (N.kForward r) (N.kReverse r)
        (N.kForward_pos r) (N.kReverse_pos r)).K_eq := rfl

/-- 【中文】产物单体项等于反应物单体项乘以净单体项：
`∏_i c_i^{β_{ir}} = (∏_i c_i^{α_{ir}}) (∏_i c_i^{ν_{ir}})`，
在 `c_i > 0` 时成立。

[English] The product monomial equals the reactant monomial times the net
monomial, `∏_i c_i^{β_{ir}} = (∏_i c_i^{α_{ir}}) (∏_i c_i^{ν_{ir}})`,
for `c_i > 0`. -/
lemma productMonomial_eq_reactant_mul_net (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (r : R) :
    N.productMonomial c r = N.reactantMonomial c r * N.netMonomial c r := by
  unfold productMonomial reactantMonomial netMonomial monomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  have hci : c i ≠ 0 := ne_of_gt (hc i)
  have h : ((N.beta r i : ℤ)) = ((N.alpha r i : ℤ)) + N.netCoeff r i := by
    unfold netCoeff
    ring
  rw [h, zpow_add₀ hci]

/-- 【中文】在正浓度下，反应物单体项严格为正。

[English] At positive concentrations, every reactant monomial is strictly
positive. -/
lemma reactantMonomial_pos (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (r : R) :
    0 < N.reactantMonomial c r := by
  unfold reactantMonomial monomial
  exact Finset.prod_pos fun i _ => zpow_pos (hc i) _

/-- 【中文】平衡常数比 `K_r = k⁺_r / k⁻_r` 严格为正。

[English] The equilibrium-constant ratio `K_r = k⁺_r / k⁻_r` is strictly
positive. -/
lemma equilibriumConstant_pos (N : ReversibleNetwork Species R) (r : R) :
    0 < N.equilibriumConstant r :=
  div_pos (N.kForward_pos r) (N.kReverse_pos r)

/-- 【中文】在正浓度 `c` 下，细致平衡的通量形式等价于净形式
`∀ r, ∏_i c_i^{ν_{ir}} = K_r`。

[English] At a positive concentration `c`, the flux form of detailed
balance is equivalent to the net form
`∀ r, ∏_i c_i^{ν_{ir}} = K_r`. -/
theorem detailedBalance_iff_net (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) :
    N.DetailedBalance c ↔ N.NetDetailedBalance c := by
  constructor
  · intro hdb r
    have hdb_r := hdb r
    rw [N.productMonomial_eq_reactant_mul_net c hc r] at hdb_r
    have hMα : N.reactantMonomial c r ≠ 0 := ne_of_gt (N.reactantMonomial_pos c hc r)
    have hkm : N.kReverse r ≠ 0 := ne_of_gt (N.kReverse_pos r)
    have h1 : N.kForward r * N.reactantMonomial c r =
        (N.kReverse r * N.netMonomial c r) * N.reactantMonomial c r := by
      rw [hdb_r]
      ring
    have h2 : N.kForward r = N.kReverse r * N.netMonomial c r :=
      mul_right_cancel₀ hMα h1
    unfold equilibriumConstant
    rw [eq_div_iff hkm]
    rw [h2]
    ring
  · intro hnet r
    rw [N.productMonomial_eq_reactant_mul_net c hc r, hnet r]
    unfold equilibriumConstant
    have hkm : N.kReverse r ≠ 0 := ne_of_gt (N.kReverse_pos r)
    field_simp [hkm]

/-- 【中文】对任意正数族 `K_r > 0` 与整数系数 `λ_r`，
`∑_r λ_r log K_r = 0` 当且仅当 `∏_r K_r^{λ_r} = 1`。

[English] For any family of positive numbers `K_r > 0` and integer
coefficients `λ_r`, `∑_r λ_r log K_r = 0` if and only if
`∏_r K_r^{λ_r} = 1`. -/
theorem log_sum_eq_zero_iff_prod_zpow_eq_one
    (K : R → ℝ) (hK : ∀ r, 0 < K r) (lam : R → ℤ) :
    (∑ r, (lam r : ℝ) * Real.log (K r) = 0) ↔
      (∏ r, K r ^ (lam r) = 1) := by
  constructor
  · intro hlog
    have hprodpos : 0 < ∏ r, K r ^ (lam r) :=
      Finset.prod_pos fun r _ => zpow_pos (hK r) _
    have hlogprod : Real.log (∏ r, K r ^ (lam r)) = 0 := by
      rw [Real.log_prod (fun r _ => zpow_ne_zero _ (ne_of_gt (hK r)))]
      rw [Finset.sum_congr rfl (fun r _ => Real.log_zpow (K r) (lam r))]
      simpa [mul_comm] using hlog
    rcases Real.log_eq_zero.mp hlogprod with h0 | h1 | hneg
    · exact absurd h0 (ne_of_gt hprodpos)
    · exact h1
    · linarith
  · intro hprod
    have hlogprod : Real.log (∏ r, K r ^ (lam r)) = 0 := by
      rw [hprod, Real.log_one]
    rw [Real.log_prod (fun r _ => zpow_ne_zero _ (ne_of_gt (hK r)))] at hlogprod
    rw [Finset.sum_congr rfl (fun r _ => Real.log_zpow (K r) (lam r))] at hlogprod
    simpa [mul_comm] using hlogprod

end ReversibleNetwork

end WEG

/-! ## ---- end source module Proofs/Algebra.lean ---- -/

/-! ## ---- begin source module Proofs/CycleStructure.lean ---- -/

/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — cycle and reversal structure / 循环关系与反向结构.

  【中文】本模块证明循环关系的代数结构与反应反向的对称性：
  * 整数循环关系对加法、取负和整数倍封闭，构成加法子群
    `cycleSubgroup`；
  * Wegscheider 乘积对循环系数可加（乘法性），零循环给出乘积 1；
  * 反向网络交换正逆反应，净化学计量变号、平衡常数取倒数；
  * 细致平衡在反向网络下等价，Wegscheider 乘积取倒数。

  【English】This module proves the algebraic structure of cycle relations
  and the symmetry of reaction reversal:
  * integer cycle relations are closed under addition, negation, and integer
    scaling, forming the additive subgroup `cycleSubgroup`;
  * the Wegscheider product is multiplicative in the cycle coefficients, and
    the zero cycle gives product 1;
  * the reversed network swaps forward and reverse reactions, negates net
    stoichiometry, and inverts equilibrium constants;
  * detailed balance is equivalent for the reversed network, and the
    Wegscheider product is inverted.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/

open Finset
open scoped BigOperators
open ChemLean.Kernel

namespace WEG

namespace ReversibleNetwork

variable {Species R : Type*} [Fintype Species] [Fintype R]

/-! ### Cycle relations form an additive subgroup / 循环关系构成加法子群 -/

/-- 【中文】零向量是整数循环关系。

[English] The zero vector is an integer cycle relation. -/
theorem cycleRelation_zero (N : ReversibleNetwork Species R) : N.CycleRelation 0 := by
  intro i
  simp

/-- 【中文】两个整数循环关系之和仍是整数循环关系。

[English] The sum of two integer cycle relations is again an integer cycle
relation. -/
theorem cycleRelation_add (N : ReversibleNetwork Species R) {lam mu : R → ℤ}
    (h1 : N.CycleRelation lam) (h2 : N.CycleRelation mu) :
    N.CycleRelation (fun r => lam r + mu r) := by
  intro i
  simp only [CycleRelation] at h1 h2 ⊢
  calc
    ∑ r, (lam r + mu r) * N.netCoeff r i
        = ∑ r, (lam r * N.netCoeff r i + mu r * N.netCoeff r i) := by
          apply Finset.sum_congr rfl
          intro r _
          ring
    _ = ∑ r, lam r * N.netCoeff r i + ∑ r, mu r * N.netCoeff r i :=
          Finset.sum_add_distrib
    _ = 0 := by rw [h1 i, h2 i, add_zero]

/-- 【中文】整数循环关系的相反数仍是整数循环关系。

[English] The negation of an integer cycle relation is again an integer
cycle relation. -/
theorem cycleRelation_neg (N : ReversibleNetwork Species R) {lam : R → ℤ}
    (h : N.CycleRelation lam) :
    N.CycleRelation (fun r => -lam r) := by
  intro i
  simp only [CycleRelation] at h ⊢
  calc
    ∑ r, (-lam r) * N.netCoeff r i = -∑ r, lam r * N.netCoeff r i := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro r _
          ring
    _ = 0 := by rw [h i, neg_zero]

/-- 【中文】整数循环关系对整数倍封闭。

[English] Integer cycle relations are closed under integer scaling. -/
theorem cycleRelation_zsmul (N : ReversibleNetwork Species R) (z : ℤ) {lam : R → ℤ}
    (h : N.CycleRelation lam) :
    N.CycleRelation (fun r => z * lam r) := by
  intro i
  simp only [CycleRelation] at h ⊢
  calc
    ∑ r, (z * lam r) * N.netCoeff r i = z * ∑ r, lam r * N.netCoeff r i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring
    _ = 0 := by rw [h i, mul_zero]

/-- 【中文】整数循环关系全体构成加法子群 `(R → ℤ)` 的加法子群。

[English] The set of all integer cycle relations forms an additive subgroup
of `(R → ℤ)`. -/
def cycleSubgroup (N : ReversibleNetwork Species R) : AddSubgroup (R → ℤ) where
  carrier := {lam | N.CycleRelation lam}
  zero_mem' := N.cycleRelation_zero
  add_mem' := fun h1 h2 => N.cycleRelation_add h1 h2
  neg_mem' := fun h => N.cycleRelation_neg h

/-! ### Multiplicativity of the Wegscheider product / Wegscheider 乘积的乘法性 -/

/-- 【中文】Wegscheider 乘积对循环系数可加：
`∏_r K_r^{λ_r + μ_r} = (∏_r K_r^{λ_r})(∏_r K_r^{μ_r})`。

[English] The Wegscheider product is additive in the cycle coefficients:
`∏_r K_r^{λ_r + μ_r} = (∏_r K_r^{λ_r})(∏_r K_r^{μ_r})`. -/
theorem wegscheiderProduct_add (N : ReversibleNetwork Species R) (lam mu : R → ℤ) :
    N.wegscheiderProduct (fun r => lam r + mu r) =
      N.wegscheiderProduct lam * N.wegscheiderProduct mu := by
  unfold wegscheiderProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [zpow_add₀ (ne_of_gt (N.equilibriumConstant_pos r))]

/-- 【中文】零循环的 Wegscheider 乘积为 1。

[English] The Wegscheider product of the zero cycle is 1. -/
theorem wegscheiderProduct_zero (N : ReversibleNetwork Species R) :
    N.wegscheiderProduct 0 = 1 := by
  simp [wegscheiderProduct]

/-- 【中文】Wegscheider 乘积对循环系数取负等于原乘积的倒数。

[English] Negating the cycle coefficients inverts the Wegscheider product. -/
theorem wegscheiderProduct_neg (N : ReversibleNetwork Species R) (lam : R → ℤ) :
    N.wegscheiderProduct (fun r => -lam r) = (N.wegscheiderProduct lam)⁻¹ := by
  unfold wegscheiderProduct
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [zpow_neg]

/-- 【中文】Wegscheider 乘积只依赖正逆速率常数：若两个网络逐反应具有相同
的 `k⁺` 与 `k⁻`，则乘积相同。这把“约束速率常数之比而非浓度”形式化。

[English] The Wegscheider product depends only on the forward and reverse
rate constants: if two networks have the same `k⁺` and `k⁻` reaction by
reaction, their products agree. This formalises the statement that the
condition constrains rate-constant ratios rather than concentrations. -/
theorem wegscheiderProduct_congr_rateConstants
    {N N' : ReversibleNetwork Species R}
    (h : ∀ r, N.kForward r = N'.kForward r ∧ N.kReverse r = N'.kReverse r)
    (lam : R → ℤ) :
    N.wegscheiderProduct lam = N'.wegscheiderProduct lam := by
  unfold wegscheiderProduct equilibriumConstant
  apply Finset.prod_congr rfl
  intro r _
  rw [(h r).1, (h r).2]

/-- 【中文】Wegscheider 对数形式也只依赖正逆速率常数；相同速率常数的两个
网络给出相同的对数条件左端。

[English] The Wegscheider logarithmic form also depends only on the forward
and reverse rate constants; two networks with the same rate constants give
the same left-hand side. -/
theorem wegscheiderLog_congr_rateConstants
    {N N' : ReversibleNetwork Species R}
    (h : ∀ r, N.kForward r = N'.kForward r ∧ N.kReverse r = N'.kReverse r)
    (lam : R → ℤ) :
    N.wegscheiderLog lam = N'.wegscheiderLog lam := by
  unfold wegscheiderLog equilibriumConstant
  apply Finset.sum_congr rfl
  intro r _
  rw [(h r).1, (h r).2]

/-! ### Reversal symmetry / 反向对称性 -/

/-- 【中文】交换正逆方向两次得到原网络。

[English] Reversing the network twice gives the original network. -/
theorem reverse_reverse (N : ReversibleNetwork Species R) :
    N.reverse.reverse = N := by
  cases N
  rfl

/-- 【中文】反向网络的净化学计量系数是原网络的相反数。

[English] The net stoichiometric coefficient of the reversed network is the
negative of the original one. -/
theorem netCoeff_reverse (N : ReversibleNetwork Species R) (r : R) (i : Species) :
    N.reverse.netCoeff r i = -N.netCoeff r i := by
  simp [netCoeff, reverse]

/-- 【中文】反向网络的平衡常数是原网络平衡常数的倒数。

[English] The equilibrium constant of the reversed network is the inverse
of the original equilibrium constant. -/
theorem equilibriumConstant_reverse (N : ReversibleNetwork Species R) (r : R) :
    N.reverse.equilibriumConstant r = (N.equilibriumConstant r)⁻¹ := by
  unfold equilibriumConstant reverse
  rw [inv_div]

/-- 【中文】细致平衡在反向网络下等价：交换正逆方向不改变通量平衡方程
的解集。

[English] Detailed balance is equivalent for the reversed network: swapping
forward and reverse does not change the solution set of the flux-balance
equations. -/
theorem detailedBalance_reverse_iff (N : ReversibleNetwork Species R)
    (c : Species → ℝ) :
    N.reverse.DetailedBalance c ↔ N.DetailedBalance c := by
  unfold DetailedBalance reverse
  constructor <;> intro h r <;> exact (h r).symm

/-- 【中文】整数循环关系在反向网络下不变：`λ` 是 `N.reverse` 的循环关系
当且仅当它是 `N` 的循环关系。净系数整体变号不改变零和条件。

[English] Integer cycle relations are invariant under network reversal: `λ`
is a cycle relation for `N.reverse` if and only if it is a cycle relation for
`N`. Flipping the sign of all net coefficients does not change the zero-sum
condition. -/
theorem cycleRelation_reverse_iff (N : ReversibleNetwork Species R) (lam : R → ℤ) :
    N.reverse.CycleRelation lam ↔ N.CycleRelation lam := by
  unfold CycleRelation
  constructor
  · intro h i
    have h' := h i
    simp only [netCoeff_reverse, mul_neg] at h'
    rw [Finset.sum_neg_distrib] at h'
    exact neg_eq_zero.mp h'
  · intro h i
    have h' := h i
    simp only [netCoeff_reverse, mul_neg]
    rw [Finset.sum_neg_distrib, h', neg_zero]

/-- 【中文】反向网络的 Wegscheider 乘积等于原网络乘积的倒数。

[English] The Wegscheider product of the reversed network is the inverse of
the original product. -/
theorem wegscheiderProduct_reverse (N : ReversibleNetwork Species R) (lam : R → ℤ) :
    N.reverse.wegscheiderProduct lam = (N.wegscheiderProduct lam)⁻¹ := by
  unfold wegscheiderProduct
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [equilibriumConstant_reverse, inv_zpow]

end ReversibleNetwork

end WEG

/-! ## ---- end source module Proofs/CycleStructure.lean ---- -/

/-! ## ---- begin source module Statements.lean ---- -/

/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — main statements and proofs / 主定理与证明.

  【中文】本文件陈述并证明理论卡片的主结果：
  * `wegscheider_product`：在正浓度 `c` 处满足细致平衡，且 `λ` 是整数
    循环关系，则 Wegscheider 乘积 `∏_r K_r^{λ_r} = 1`；
  * `wegscheider_log_iff_product`：在 `K_r > 0` 时，对数形式
    `∑_r λ_r log K_r = 0` 与乘积形式等价；
  * `wegscheider_log`：同样的假设下对数形式为零；
  * `weg_main`：把乘积形式与对数形式组合为一个主定理。

  这些结果是细致平衡的必要条件；它们只约束速率常数之比，不求解平衡
  浓度，也不声称 Wegscheider 条件本身足以保证存在正平衡或细致平衡实现。

  【English】This file states and proves the main results of the theory card:
  * `wegscheider_product`: if detailed balance holds at a positive
    concentration `c` and `λ` is an integer cycle relation, then the
    Wegscheider product `∏_r K_r^{λ_r} = 1`;
  * `wegscheider_log_iff_product`: when `K_r > 0`, the logarithmic form
    `∑_r λ_r log K_r = 0` is equivalent to the product form;
  * `wegscheider_log`: the logarithmic form vanishes under the same
    hypotheses;
  * `weg_main`: the product and logarithmic forms combined into one main
    theorem.

  These results are necessary conditions for detailed balance; they constrain
  only rate-constant ratios, do not solve for equilibrium concentrations, and
  do not claim that the Wegscheider conditions alone guarantee a positive
  equilibrium or a detailed-balanced realization.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/

open Finset
open scoped BigOperators
open ChemLean.Kernel

namespace WEG

namespace ReversibleNetwork

variable {Species R : Type*} [Fintype Species] [Fintype R]

/-- 【中文】**Wegscheider 循环条件（乘积形式）。**

设 `N` 是可逆理想 mass-action 网络，`c` 是正浓度向量，且 `c` 处满足
细致平衡：
`∀ r, k⁺_r ∏_i c_i^{α_{ir}} = k⁻_r ∏_i c_i^{β_{ir}}`。
若整数系数 `λ` 满足循环关系 `∀ i, ∑_r λ_r ν_{ir} = 0`，则
`∏_r K_r^{λ_r} = 1`。

证明把细致平衡化为 `∏_i c_i^{ν_{ir}} = K_r`，对每个 `r` 取 `λ_r` 次幂，
交换有限乘积，利用 `∑_r λ_r ν_{ir} = 0` 消去所有浓度因子。

[English] **Wegscheider cycle condition (product form).**

Let `N` be a reversible ideal mass-action network, let `c` be a positive
concentration vector satisfying detailed balance,
`∀ r, k⁺_r ∏_i c_i^{α_{ir}} = k⁻_r ∏_i c_i^{β_{ir}}`.
If integer coefficients `λ` satisfy the cycle relation
`∀ i, ∑_r λ_r ν_{ir} = 0`, then `∏_r K_r^{λ_r} = 1`.

The proof rewrites detailed balance as `∏_i c_i^{ν_{ir}} = K_r`, raises each
equation to the power `λ_r`, exchanges the finite products, and uses
`∑_r λ_r ν_{ir} = 0` to cancel every concentration factor. -/
theorem wegscheider_product (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (hdb : N.DetailedBalance c)
    (lam : R → ℤ) (hcycle : N.CycleRelation lam) :
    N.wegscheiderProduct lam = 1 := by
  have hnet : ∀ r, N.netMonomial c r = N.equilibriumConstant r :=
    (N.detailedBalance_iff_net c hc).mp hdb
  unfold wegscheiderProduct
  calc
    ∏ r, N.equilibriumConstant r ^ lam r
        = ∏ r, N.netMonomial c r ^ lam r := by
          apply Finset.prod_congr rfl
          intro r _
          rw [hnet r]
    _ = ∏ r, (∏ i, c i ^ N.netCoeff r i) ^ lam r := by
          simp only [netMonomial, monomial]
    _ = ∏ r, ∏ i, c i ^ (N.netCoeff r i * lam r) := by
          apply Finset.prod_congr rfl
          intro r _
          rw [← Finset.prod_zpow]
          apply Finset.prod_congr rfl
          intro i _
          rw [zpow_mul]
    _ = ∏ i, ∏ r, c i ^ (N.netCoeff r i * lam r) := Finset.prod_comm
    _ = ∏ i, c i ^ (∑ r, N.netCoeff r i * lam r) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [prod_zpow_eq_zpow_sum]
          exact ne_of_gt (hc i)
    _ = ∏ i, c i ^ (0 : ℤ) := by
          apply Finset.prod_congr rfl
          intro i _
          have hzero : ∑ r, N.netCoeff r i * lam r = 0 := by
            rw [← hcycle i]
            apply Finset.sum_congr rfl
            intro r _
            ring
          rw [hzero]
    _ = 1 := by simp

/-- 【中文】在 `K_r > 0` 时，Wegscheider 对数条件
`∑_r λ_r log K_r = 0` 与乘积条件 `∏_r K_r^{λ_r} = 1` 等价。
这里 `log` 是自然对数，与卡片的 `ln` 相同。

[English] When `K_r > 0`, the Wegscheider logarithmic condition
`∑_r λ_r log K_r = 0` is equivalent to the product condition
`∏_r K_r^{λ_r} = 1`. Here `log` is the natural logarithm, the card's `ln`. -/
theorem wegscheider_log_iff_product (N : ReversibleNetwork Species R) (lam : R → ℤ) :
    N.wegscheiderLog lam = 0 ↔ N.wegscheiderProduct lam = 1 := by
  unfold wegscheiderLog wegscheiderProduct
  exact log_sum_eq_zero_iff_prod_zpow_eq_one
    (fun r => N.equilibriumConstant r) N.equilibriumConstant_pos lam

/-- 【中文】**Wegscheider 循环条件（对数形式）。**

在与 `wegscheider_product` 相同的假设下，
`∑_r λ_r log K_r = 0`。由于每个 `K_r = k⁺_r/k⁻_r > 0`，对数条件与乘积
条件等价；证明先得到乘积为 1，再对乘积取自然对数。

[English] **Wegscheider cycle condition (logarithmic form).**

Under the same hypotheses as `wegscheider_product`,
`∑_r λ_r log K_r = 0`. Since each `K_r = k⁺_r/k⁻_r > 0`, the logarithmic
condition is equivalent to the product condition; the proof first obtains
product 1 and then takes the natural logarithm. -/
theorem wegscheider_log (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (hdb : N.DetailedBalance c)
    (lam : R → ℤ) (hcycle : N.CycleRelation lam) :
    N.wegscheiderLog lam = 0 := by
  have hprod : N.wegscheiderProduct lam = 1 :=
    N.wegscheider_product c hc hdb lam hcycle
  exact (N.wegscheider_log_iff_product lam).mpr hprod

/-- 【中文】**主定理：细致平衡的 Wegscheider 循环条件。**

设 `N` 是可逆理想 mass-action 网络，`c` 是正浓度向量且在该处满足细致
平衡，`λ` 是整数循环关系。则同时有
`∏_r K_r^{λ_r} = 1` 与 `∑_r λ_r log K_r = 0`。

这两个等式只涉及速率常数之比 `K_r = k⁺_r/k⁻_r`，不涉及浓度；它们是细致
平衡的必要条件，而不是 Wegscheider 条件本身的存在性定理。

[English] **Main theorem: Wegscheider cycle conditions for detailed
balance.**

Let `N` be a reversible ideal mass-action network, let `c` be a positive
concentration vector satisfying detailed balance, and let `λ` be an integer
cycle relation. Then both
`∏_r K_r^{λ_r} = 1` and `∑_r λ_r log K_r = 0` hold.

These identities involve only the rate-constant ratios
`K_r = k⁺_r/k⁻_r`, not concentrations; they are necessary conditions for
detailed balance, not an existence theorem for Wegscheider-compatible
networks. -/
theorem weg_main (N : ReversibleNetwork Species R)
    (c : Species → ℝ) (hc : ∀ i, 0 < c i) (hdb : N.DetailedBalance c)
    (lam : R → ℤ) (hcycle : N.CycleRelation lam) :
    N.wegscheiderProduct lam = 1 ∧ N.wegscheiderLog lam = 0 :=
  ⟨N.wegscheider_product c hc hdb lam hcycle,
   N.wegscheider_log c hc hdb lam hcycle⟩

end ReversibleNetwork

end WEG

/-! ## ---- end source module Statements.lean ---- -/

/-! ## ---- begin source module Proofs/Examples.lean ---- -/

/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — concrete checks / 具体实例检查.

  【中文】本模块给出两个具体的可逆网络，用来非平凡地检验主定理：
  * 两物种两反应循环 `A ⇌ B` 与 `B ⇌ A`，循环系数 `(1,1)`，得到
    `K₀ K₁ = 1`；
  * 三物种三反应循环 `A ⇌ B ⇌ C ⇌ A`，循环系数 `(1,1,1)`，得到经典的
    `K₀ K₁ K₂ = 1` 与 `log K₀ + log K₁ + log K₂ = 0`；
  * 非循环系数 `(1,0,0)` 不满足循环关系，其 Wegscheider 乘积为
    `K₀ = 2 ≠ 1`，说明循环假设不是装饰性的。

  这些例子都通过主定理 `wegscheider_product` / `wegscheider_log` 证明，
  而不是直接展开定义。

  【English】This module provides two concrete reversible networks that
  check the main theorem nontrivially:
  * the two-species two-reaction cycle `A ⇌ B` and `B ⇌ A` with cycle
    coefficients `(1,1)`, giving `K₀ K₁ = 1`;
  * the three-species three-reaction cycle `A ⇌ B ⇌ C ⇌ A` with cycle
    coefficients `(1,1,1)`, giving the classical `K₀ K₁ K₂ = 1` and
    `log K₀ + log K₁ + log K₂ = 0`;
  * the non-cycle coefficients `(1,0,0)` violate the cycle relation and give
    Wegscheider product `K₀ = 2 ≠ 1`, showing that the cycle hypothesis is
    not decorative.

  These examples are proved through the main theorems
  `wegscheider_product` / `wegscheider_log`, not by unfolding definitions.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/

open Finset
open scoped BigOperators

namespace WEG

namespace ReversibleNetwork

noncomputable section

/-! ### Two-species two-reaction cycle / 两物种两反应循环 -/

/-- 【中文】两物种两反应循环：反应 0 为 `A → B`，反应 1 为 `B → A`；
取 `k⁺ = (2,1)`、`k⁻ = (1,2)`。

[English] Two-species two-reaction cycle: reaction 0 is `A → B`, reaction 1
is `B → A`; take `k⁺ = (2,1)` and `k⁻ = (1,2)`. -/
def twoSpeciesNetwork : ReversibleNetwork (Fin 2) (Fin 2) where
  alpha := ![![1, 0], ![0, 1]]
  beta := ![![0, 1], ![1, 0]]
  kForward := ![2, 1]
  kReverse := ![1, 2]
  kForward_pos := by intro r; fin_cases r <;> norm_num
  kReverse_pos := by intro r; fin_cases r <;> norm_num

/-- 【中文】两物种检查用的正浓度向量 `(1,2)`。

[English] Positive concentration vector `(1,2)` used for the two-species
check. -/
def twoSpeciesConcentration : Fin 2 → ℝ := ![1, 2]

/-- 【中文】`(1,2)` 是正浓度向量。

[English] `(1,2)` is a positive concentration vector. -/
theorem twoSpeciesConcentration_pos : ∀ i, 0 < twoSpeciesConcentration i := by
  intro i
  fin_cases i <;> norm_num [twoSpeciesConcentration]

/-- 【中文】两物种网络在 `c = (1,2)` 处满足细致平衡。

[English] The two-species network satisfies detailed balance at `c = (1,2)`. -/
theorem twoSpecies_detailedBalance :
    twoSpeciesNetwork.DetailedBalance twoSpeciesConcentration := by
  intro r
  fin_cases r <;>
    simp [reactantMonomial, productMonomial, monomial,
      twoSpeciesNetwork, twoSpeciesConcentration]

/-- 【中文】`(1,1)` 是两物种网络的整数循环关系。

[English] `(1,1)` is an integer cycle relation for the two-species network. -/
theorem twoSpecies_cycle : twoSpeciesNetwork.CycleRelation ![1, 1] := by
  intro i
  fin_cases i <;>
    simp [netCoeff, twoSpeciesNetwork, Fin.sum_univ_two]

/-- 【中文】两反应 Wegscheider 条件 `K₀ K₁ = 1`。

[English] The two-reaction Wegscheider condition `K₀ K₁ = 1`. -/
theorem twoSpecies_wegscheider :
    twoSpeciesNetwork.wegscheiderProduct ![1, 1] = 1 :=
  twoSpeciesNetwork.wegscheider_product twoSpeciesConcentration
    twoSpeciesConcentration_pos twoSpecies_detailedBalance ![1, 1] twoSpecies_cycle

/-- 【中文】两反应的对数 Wegscheider 条件 `log K₀ + log K₁ = 0`。

[English] The two-reaction logarithmic Wegscheider condition
`log K₀ + log K₁ = 0`. -/
theorem twoSpecies_wegscheider_log :
    twoSpeciesNetwork.wegscheiderLog ![1, 1] = 0 :=
  twoSpeciesNetwork.wegscheider_log twoSpeciesConcentration
    twoSpeciesConcentration_pos twoSpecies_detailedBalance ![1, 1] twoSpecies_cycle

/-- 【中文】两物种实例同时满足 `weg_main` 的乘积与对数两个分量。

[English] The two-species instance satisfies both components of
`weg_main` simultaneously. -/
theorem twoSpecies_weg_main :
    twoSpeciesNetwork.wegscheiderProduct ![1, 1] = 1 ∧
      twoSpeciesNetwork.wegscheiderLog ![1, 1] = 0 :=
  twoSpeciesNetwork.weg_main twoSpeciesConcentration
    twoSpeciesConcentration_pos twoSpecies_detailedBalance ![1, 1] twoSpecies_cycle

/-! ### Three-species three-reaction cycle / 三物种三反应循环 -/

/-- 【中文】三物种三反应循环：反应 0 为 `A → B`，反应 1 为 `B → C`，
反应 2 为 `C → A`；取 `k⁺ = (1,1,1)`、`k⁻ = (1/2,1/2,4)`。

[English] Three-species three-reaction cycle: reaction 0 is `A → B`,
reaction 1 is `B → C`, reaction 2 is `C → A`; take `k⁺ = (1,1,1)` and
`k⁻ = (1/2,1/2,4)`. -/
def threeSpeciesNetwork : ReversibleNetwork (Fin 3) (Fin 3) where
  alpha := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  beta := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  kForward := ![1, 1, 1]
  kReverse := ![1 / 2, 1 / 2, 4]
  kForward_pos := by intro r; fin_cases r <;> norm_num
  kReverse_pos := by intro r; fin_cases r <;> norm_num

/-- 【中文】三物种检查用的正浓度向量 `(1,2,4)`。

[English] Positive concentration vector `(1,2,4)` used for the
three-species check. -/
def threeSpeciesConcentration : Fin 3 → ℝ := ![1, 2, 4]

/-- 【中文】`(1,2,4)` 是正浓度向量。

[English] `(1,2,4)` is a positive concentration vector. -/
theorem threeSpeciesConcentration_pos : ∀ i, 0 < threeSpeciesConcentration i := by
  intro i
  fin_cases i <;> norm_num [threeSpeciesConcentration]

/-- 【中文】三物种网络在 `c = (1,2,4)` 处满足细致平衡。

[English] The three-species network satisfies detailed balance at
`c = (1,2,4)`. -/
theorem threeSpecies_detailedBalance :
    threeSpeciesNetwork.DetailedBalance threeSpeciesConcentration := by
  intro r
  fin_cases r <;>
    simp [reactantMonomial, productMonomial, monomial,
      threeSpeciesNetwork, threeSpeciesConcentration, Fin.prod_univ_three]
  norm_num

/-- 【中文】细致平衡的净形式：`∏_i c_i^{ν_{ir}} = K_r` 在三物种实例中
成立，由等价定理 `detailedBalance_iff_net` 得到。

[English] The net form of detailed balance, `∏_i c_i^{ν_{ir}} = K_r`, holds
in the three-species instance; it is obtained from the equivalence theorem
`detailedBalance_iff_net`. -/
theorem threeSpecies_netDetailedBalance :
    threeSpeciesNetwork.NetDetailedBalance threeSpeciesConcentration :=
  (threeSpeciesNetwork.detailedBalance_iff_net threeSpeciesConcentration
    threeSpeciesConcentration_pos).mp threeSpecies_detailedBalance

/-- 【中文】`(1,1,1)` 是三物种网络的整数循环关系。

[English] `(1,1,1)` is an integer cycle relation for the three-species
network. -/
theorem threeSpecies_cycle : threeSpeciesNetwork.CycleRelation ![1, 1, 1] := by
  intro i
  fin_cases i <;>
    simp [netCoeff, threeSpeciesNetwork, Fin.sum_univ_three]

/-- 【中文】经典的三反应 Wegscheider 条件 `K₀ K₁ K₂ = 1`。

[English] The classical three-reaction Wegscheider condition
`K₀ K₁ K₂ = 1`. -/
theorem threeSpecies_wegscheider :
    threeSpeciesNetwork.wegscheiderProduct ![1, 1, 1] = 1 :=
  threeSpeciesNetwork.wegscheider_product threeSpeciesConcentration
    threeSpeciesConcentration_pos threeSpecies_detailedBalance ![1, 1, 1]
    threeSpecies_cycle

/-- 【中文】三反应的对数 Wegscheider 条件
`log K₀ + log K₁ + log K₂ = 0`。

[English] The three-reaction logarithmic Wegscheider condition
`log K₀ + log K₁ + log K₂ = 0`. -/
theorem threeSpecies_wegscheider_log :
    threeSpeciesNetwork.wegscheiderLog ![1, 1, 1] = 0 :=
  threeSpeciesNetwork.wegscheider_log threeSpeciesConcentration
    threeSpeciesConcentration_pos threeSpecies_detailedBalance ![1, 1, 1]
    threeSpecies_cycle

/-- 【中文】三物种实例同时满足 `weg_main` 的乘积与对数两个分量，直接检验
组合主定理。

[English] The three-species instance satisfies both components of `weg_main`
simultaneously, directly checking the combined main theorem. -/
theorem threeSpecies_weg_main :
    threeSpeciesNetwork.wegscheiderProduct ![1, 1, 1] = 1 ∧
      threeSpeciesNetwork.wegscheiderLog ![1, 1, 1] = 0 :=
  threeSpeciesNetwork.weg_main threeSpeciesConcentration
    threeSpeciesConcentration_pos threeSpecies_detailedBalance ![1, 1, 1]
    threeSpecies_cycle

/-- 【中文】三反应循环系数 `(1,1,1)` 非零，因此循环假设不是空洞的。

[English] The three-reaction cycle coefficients `(1,1,1)` are nonzero, so
the cycle hypothesis is not vacuous. -/
theorem threeSpecies_cycle_ne_zero :
    (![1, 1, 1] : Fin 3 → ℤ) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- 【中文】`(1,0,0)` 不满足三物种网络的循环关系：在物种 `A` 上的
净系数之和为 `-1 ≠ 0`。

[English] `(1,0,0)` does not satisfy the cycle relation for the
three-species network: the sum of net coefficients at species `A` is
`-1 ≠ 0`. -/
theorem threeSpecies_not_cycle : ¬ threeSpeciesNetwork.CycleRelation ![1, 0, 0] := by
  intro h
  have h0 := h 0
  simp [netCoeff, threeSpeciesNetwork, Fin.sum_univ_three] at h0

/-- 【中文】非循环系数 `(1,0,0)` 的 Wegscheider 乘积为 `K₀ = 2 ≠ 1`，
说明若去掉循环假设，乘积条件不成立。

[English] The Wegscheider product for the non-cycle coefficients `(1,0,0)`
is `K₀ = 2 ≠ 1`, showing that the product condition fails when the cycle
hypothesis is dropped. -/
theorem threeSpecies_product_not_one :
    threeSpeciesNetwork.wegscheiderProduct ![1, 0, 0] ≠ 1 := by
  norm_num [wegscheiderProduct, equilibriumConstant, threeSpeciesNetwork,
    Fin.prod_univ_three]

/-- 【中文】反向三物种网络的 Wegscheider 乘积仍为 1；这是
`wegscheiderProduct_reverse` 的一个具体实例。

[English] The reversed three-species network still has Wegscheider product
1; this is a concrete instance of `wegscheiderProduct_reverse`. -/
theorem threeSpecies_reverse_wegscheider :
    threeSpeciesNetwork.reverse.wegscheiderProduct ![1, 1, 1] = 1 := by
  rw [wegscheiderProduct_reverse, threeSpecies_wegscheider, inv_one]

end

end ReversibleNetwork

end WEG

/-! ## ---- end source module Proofs/Examples.lean ---- -/

