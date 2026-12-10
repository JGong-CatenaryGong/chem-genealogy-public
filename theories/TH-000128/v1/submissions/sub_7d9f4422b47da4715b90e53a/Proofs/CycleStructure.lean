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
import Definitions
import Proofs.Algebra
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Ring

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
