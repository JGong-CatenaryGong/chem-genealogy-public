/-
  Wegscheider Cycle Conditions for Detailed Balance (TH-000128)
  — root module and axiom audit / 根模块与公理审计.

  【中文】本工件形式化细致平衡的 Wegscheider 循环条件：
  * 可逆理想 mass-action 网络、净化学计量 `ν_{ir} = β_{ir} - α_{ir}`、
    正逆速率常数之比 `K_r = k⁺_r / k⁻_r`；
  * 正浓度处的细致平衡方程及其净形式 `∏_i c_i^{ν_{ir}} = K_r`；
  * 整数循环关系 `∑_r λ_r ν_{ir} = 0`；
  * 主定理：`∏_r K_r^{λ_r} = 1` 与 `∑_r λ_r log K_r = 0`；
  * 循环关系的加法子群结构与正逆反应反向的对称性；
  * 两物种、三物种循环的具体实例，以及非循环系数的反例检查。

  未声称的内容：不包含质量作用 ODE 的动力学稳定性、平衡浓度存在性、
  Wegscheider 条件的充分性或具体网络的详细平衡实现算法。主定理只给出
  细致平衡的必要条件。

  【English】This artifact formalises the Wegscheider cycle conditions for
  detailed balance:
  * reversible ideal mass-action networks, net stoichiometry
    `ν_{ir} = β_{ir} - α_{ir}`, and rate-constant ratios
    `K_r = k⁺_r / k⁻_r`;
  * the detailed-balance equation at positive concentrations and its net
    form `∏_i c_i^{ν_{ir}} = K_r`;
  * integer cycle relations `∑_r λ_r ν_{ir} = 0`;
  * the main theorem: `∏_r K_r^{λ_r} = 1` and
    `∑_r λ_r log K_r = 0`;
  * the additive-subgroup structure of cycle relations and the reversal
    symmetry of forward/reverse reactions;
  * concrete two-species and three-species cycles, plus a non-cycle
    counter-check.

  Not claimed: kinetic stability of a mass-action ODE, existence of an
  equilibrium concentration, sufficiency of the Wegscheider conditions, or
  an algorithm for detailed-balanced realizations of a concrete network.
  The main theorem only gives necessary conditions for detailed balance.

  Module layout / 模块结构:
  * `Definitions.lean` — networks, stoichiometry, detailed balance, cycle
    relations, Wegscheider product/log;
  * `Proofs/Algebra.lean` — algebraic identities and the flux/net
    equivalence;
  * `Proofs/CycleStructure.lean` — cycle subgroup and reversal symmetry;
  * `Statements.lean` — main theorems and proofs;
  * `Proofs/Examples.lean` — concrete two- and three-species checks;
  * `Theory.lean` — this root module and the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
import Proofs

/-! Axiom audit of the primary declaration and its supporting theorems.
The expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms WEG.ReversibleNetwork.wegscheider_product
#print axioms WEG.ReversibleNetwork.wegscheider_log
#print axioms WEG.ReversibleNetwork.weg_main
#print axioms WEG.ReversibleNetwork.detailedBalance_iff_net
#print axioms WEG.ReversibleNetwork.log_sum_eq_zero_iff_prod_zpow_eq_one
#print axioms WEG.ReversibleNetwork.wegscheiderProduct_add
#print axioms WEG.ReversibleNetwork.wegscheiderProduct_reverse
#print axioms WEG.ReversibleNetwork.cycleRelation_reverse_iff
#print axioms WEG.ReversibleNetwork.twoSpecies_weg_main
#print axioms WEG.ReversibleNetwork.threeSpecies_weg_main
#print axioms WEG.ReversibleNetwork.twoSpecies_wegscheider
#print axioms WEG.ReversibleNetwork.threeSpecies_wegscheider
#print axioms WEG.ReversibleNetwork.threeSpecies_wegscheider_log
#print axioms WEG.ReversibleNetwork.threeSpecies_not_cycle
#print axioms WEG.ReversibleNetwork.threeSpecies_product_not_one
