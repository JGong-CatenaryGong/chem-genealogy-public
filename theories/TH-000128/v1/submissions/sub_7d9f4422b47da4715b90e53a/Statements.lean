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
import Definitions
import Proofs.Algebra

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
