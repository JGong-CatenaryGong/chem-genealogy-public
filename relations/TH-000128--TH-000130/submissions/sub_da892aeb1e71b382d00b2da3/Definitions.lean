/-
  Relation artifact — TH-000128 ("Wegscheider Cycle Conditions for Detailed
  Balance", namespace `WEG`) versus TH-000130 ("Complex-Balanced Equilibria and
  the Logarithmic Lyapunov Function", namespace `CBLYAP`).

  Definitions module: the symbol mapping between the two accepted interfaces and
  the explicit bridge premise that makes the two theories comparable.

  【中文】定义模块：两个已接受接口之间的符号映射，以及使二者可比较的显式桥前提。

  * `toMassAction` 把左理论的有限可逆理想 mass-action 网络（整数化学计量系数）
    **翻译**为右理论的 `MassActionNetwork`（实数动力学级数），速率常数原样搬运。
    这是符号映射，不是新增物理假设。
  * `IsWegscheiderRealization N W` 是**桥前提**：右网络的速率常数与实数级数逐项
    等于左网络的数据。对 `toMassAction W` 它按定义成立
    （`isWegscheiderRealization_toMassAction`），对任意右网络则是一个显式假设。
  * `ComplexBalance` 是右理论**卡片文字**所述的复平衡条件
    `∑_r ν_{r,i}(ln F_r − ln R_r) = 0`；右工件实际使用的是更强的逐对平衡
    `CBLYAP.MassActionNetwork.PairBalanced`（见其 premise gap）。
  * `bridgeConvention` 记录两侧共用的浓度/速率常数约定。

  本模块不引入任何新公理、不做数值单位换算，也不声称左理论的循环条件与右理论的
  Lyapunov 函数是同一个数学对象。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace ChemRelation

/-! ### Conventions shared by the two sides / 两侧共用的约定 -/

/-- 【中文】两侧共用的化学计量与浓度约定：净化学计量取 IUPAC 符号约定（反应物为
负、产物为正），浓度为正实数；右理论的对数形式要求 `c_i > 0`，左理论的
`DetailedBalance` 同样在 `c_i > 0` 处陈述。

[English] The stoichiometric and concentration convention shared by both sides:
net stoichiometry follows the IUPAC sign convention (reactants negative, products
positive) and concentrations are positive reals; the right theory's logarithmic
flux form requires `c_i > 0`, and the left theory's `DetailedBalance` is likewise
stated at `c_i > 0`. -/
def bridgeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "ν, c"
    unit := "1 (ν dimensionless); mol/L (c)"
    reference := "IUPAC: reactants negative, products positive; positive concentrations" }

/-! ### The symbol mapping / 符号映射 -/

/-- 【中文】把左理论的有限可逆理想 mass-action 网络翻译为右理论的
`MassActionNetwork`：

  * 速率常数逐项搬运（`kForward`, `kReverse` 连同其正性证明）；
  * 右理论的实数动力学级数 `expForward r i`、`expReverse r i` 取左理论的整数
    化学计量系数 `α_{ir}`、`β_{ir}` 的实数像。

这是纯符号映射：不改变任何数据、不新增假设。反向映射（从右到左）只在级数取非负
整数值时存在，见 `IsWegscheiderRealization`。

[English] Translate a left-theory finite reversible ideal mass-action network into
the right theory's `MassActionNetwork`:

  * the rate constants are transported term by term (`kForward`, `kReverse`,
    together with their positivity proofs);
  * the right theory's real kinetic orders `expForward r i`, `expReverse r i` are
    the real images of the left theory's integer stoichiometric coefficients
    `α_{ir}`, `β_{ir}`.

This is a pure symbol mapping: no data is changed and no assumption is added.  The
inverse mapping (right to left) exists only when the orders take nonnegative
integer values, see `IsWegscheiderRealization`. -/
def toMassAction {n m : ℕ} (W : WEG.ReversibleNetwork (Fin n) (Fin m)) :
    CBLYAP.MassActionNetwork n m where
  kForward := W.kForward
  kReverse := W.kReverse
  expForward := fun r i => (W.alpha r i : ℝ)
  expReverse := fun r i => (W.beta r i : ℝ)
  kForward_pos := W.kForward_pos
  kReverse_pos := W.kReverse_pos

/-- 【中文】**桥前提 B1：Wegscheider 实现。**

右理论的网络 `N` 是左理论网络 `W` 的同一物理网络：物种与反应指标类型一致
（`Fin n` 与 `Fin m`），速率常数逐项相等，且右理论的实数动力学级数逐项等于
左理论整数化学计量系数的实数像：
`expForward r i = α_{ir}`、`expReverse r i = β_{ir}`。

这不是两卡已断言的结论——左卡片用整数化学计量与浓度幂，右卡片用实数级数的
对数线性通量——而是本关系显式引入的桥前提。对 `toMassAction W` 它按定义成立。

[English] **Bridge premise B1: Wegscheider realization.**

The right-theory network `N` is the same physical network as the left-theory
network `W`: species and reaction index types agree (`Fin n` and `Fin m`), the
rate constants are equal term by term, and the right theory's real kinetic orders
equal the real images of the left theory's integer stoichiometric coefficients:
`expForward r i = α_{ir}`, `expReverse r i = β_{ir}`.

This is not a consequence asserted by either card — the left card works with
integer coefficients and concentration powers, the right card with real orders and
log-linear fluxes — but an explicit bridge premise of this relation.  It holds by
definition for `toMassAction W`. -/
structure IsWegscheiderRealization {n m : ℕ}
    (N : CBLYAP.MassActionNetwork n m) (W : WEG.ReversibleNetwork (Fin n) (Fin m)) :
    Prop where
  /-- Forward kinetic orders are the integer reactant coefficients. -/
  expForward_eq : ∀ r i, N.expForward r i = (W.alpha r i : ℝ)
  /-- Reverse kinetic orders are the integer product coefficients. -/
  expReverse_eq : ∀ r i, N.expReverse r i = (W.beta r i : ℝ)
  /-- Forward rate constants agree. -/
  kForward_eq : ∀ r, N.kForward r = W.kForward r
  /-- Reverse rate constants agree. -/
  kReverse_eq : ∀ r, N.kReverse r = W.kReverse r

/-! ### The right card's complex-balance premise / 右卡片文字中的复平衡前提 -/

/-- 【中文】右理论**卡片文字**所述的复平衡条件：存在正浓度向量 `cs`，使得对每个
物种 `i` 都有
`∑_r ν_{r,i} (ln F_r(cs) − ln R_r(cs)) = 0`。

右工件实际使用的是更强的逐对平衡 `CBLYAP.MassActionNetwork.PairBalanced`
（其 premise gap 已明示）；本定义把卡片文字的条件显式写出，用于检查桥前提与
卡片前提的相容性。

[English] The complex-balance condition stated by the right card's text: there is a
positive concentration vector `cs` such that for every species `i`,
`∑_r ν_{r,i} (ln F_r(cs) − ln R_r(cs)) = 0`.

The right artefact actually uses the strictly stronger pair-by-pair balance
`CBLYAP.MassActionNetwork.PairBalanced` (its premise gap says so); this definition
spells out the card-text condition in order to check the compatibility of the
bridge with the card premise. -/
def ComplexBalance {n m : ℕ} (N : CBLYAP.MassActionNetwork n m) (cs : Fin n → ℝ) : Prop :=
  ∀ i, ∑ r, (N.netStoichiometry r).coeff i *
    (Real.log (N.forwardFlux cs r) - Real.log (N.reverseFlux cs r)) = 0

end ChemRelation
