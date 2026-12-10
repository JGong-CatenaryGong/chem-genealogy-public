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
import Statements
import Proofs.CycleStructure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
