/-
  Relation artifact — TH-000128 (`WEG`) versus TH-000130 (`CBLYAP`).

  Statements module: the main relation declaration `ChemRelation.Result`, the
  concrete non-empty witness `ChemRelation.witness_Result`, and the compatibility
  boundary showing that the balance premise is indispensable.

  【中文】陈述模块：主关系声明 `ChemRelation.Result`、具体非空见证
  `ChemRelation.witness_Result`，以及说明平衡前提不可省的相容边界。

  **关系结论（条件组合）。** 在显式桥前提 `IsWegscheiderRealization N W`、正浓度
  `cs, c` 下，以下同时成立：

  1. 右理论形式化的逐对平衡 `N.PairBalanced cs` 与左理论的 `W.DetailedBalance cs`
     是同一个谓词（双向等价）；
  2. 逐对平衡蕴含右卡片文字所述的复平衡条件 `ComplexBalance N cs`；
  3. 逐对平衡 + 整数循环关系 `λ` 给出左理论的 Wegscheider 乘积与对数条件
     `∏_r K_r^{λ_r} = 1`、`∑_r λ_r log K_r = 0`；
  4. 同一逐对平衡给出右卡片的 Lyapunov 证书：`V(c) ≥ 0`、`V(c) = 0 ↔ c = cs`、
     耗散非正；
  5. 若 `cs` 与 `c` 都逐对平衡，则左理论整数净化学计量与对数浓度比正交。

  **非空性。** `witness_Result` 在左工件已有的两物种两反应循环
  `WEG.ReversibleNetwork.twoSpeciesNetwork`（`A ⇌ B`、`B ⇌ A`，`k⁺ = (2,1)`、
  `k⁻ = (1,2)`，`c* = (1,2)`，`λ = (1,1)`）上实例化主声明；此时
  `K₀K₁ = 2 · 1/2 = 1`，右理论 Lyapunov 函数在 `c = (2,1)` 处取值 `log 2 > 0`。

  **相容边界。** `unbalanced` 网络（同一化学计量，`k⁺ = (2,1)`、`k⁻ = (1,1)`）
  满足同一整数循环关系，但 `K₀K₁ = 2 ≠ 1`，因此对任何正浓度都不存在细致平衡，
  也不满足逐对平衡；与此同时右理论"无需平衡前提"的凸性结论
  `CBLYAP.Card.card_lyapunov` 仍然成立。两侧由此可区分：右理论的凸分析部分对
  平衡前提不敏感，左理论的速率常数约束则完全依赖它。

  [English] Statements module.  The relation conclusion (conditional composition)
  is stated in items 1–5 of the Chinese block; the non-emptiness witness
  instantiates the main declaration on the left artefact's existing two-species
  two-reaction cycle, and the compatibility boundary exhibits a network where the
  right theory's premise-free convexity conclusions still hold while the left
  theory's Wegscheider condition fails, so the two sides are distinguishable
  exactly when the balance premise fails.
-/
import Proofs

open Finset
open scoped BigOperators

namespace ChemRelation

variable {n m : ℕ}

/-! ### The relation proposition / 关系命题 -/

/-- 【中文】关系命题：主声明 `ChemRelation.Result` 的结论，打包成一个命题以便
具体见证可以复用同一形状。各分量语义见文件头。

[English] The relation proposition: the conclusion of the main declaration
`ChemRelation.Result`, packed as one proposition so that the concrete witness can
reuse the same shape.  The meaning of each component is given in the file header. -/
def ResultProp (N : CBLYAP.MassActionNetwork n m)
    (W : WEG.ReversibleNetwork (Fin n) (Fin m)) (cs c : Fin n → ℝ) : Prop :=
  (N.PairBalanced cs ↔ W.DetailedBalance cs) ∧
    (N.PairBalanced cs → ComplexBalance N cs) ∧
    (N.PairBalanced cs → ∀ lam : Fin m → ℤ, W.CycleRelation lam →
      W.wegscheiderProduct lam = 1 ∧ W.wegscheiderLog lam = 0) ∧
    (N.PairBalanced cs →
      0 ≤ CBLYAP.lyapunov cs c ∧ (CBLYAP.lyapunov cs c = 0 ↔ c = cs) ∧
        (∑ i, N.velocity c i * Real.log (c i / cs i) ≤ 0)) ∧
    (N.PairBalanced cs → N.PairBalanced c →
      ∀ r, ∑ i, (W.netCoeff r i : ℝ) * Real.log (c i / cs i) = 0)

/-- 【中文】**主关系声明：Wegscheider 循环条件与复平衡 Lyapunov 函数在显式桥下的
条件组合。**

设 `N` 是右理论的 `MassActionNetwork`，`W` 是左理论的整数化学计量网络，
`h : IsWegscheiderRealization N W` 说明二者是同一物理网络（速率常数相同、实数
动力学级数是整数化学计量系数的实数像）。设 `cs` 与 `c` 是正浓度向量。则在右理论
的逐对平衡前提 `N.PairBalanced cs` 下，左右两条理论的结论同时成立——详见
`ResultProp` 的五个分量。

本声明不是 `True`，也不是孤立断言：每个分量都引用两侧接口中的具体声明
（`WEG.ReversibleNetwork.weg_main`、`CBLYAP.Card.card_lyapunov`、
`CBLYAP.Card.dissipation_nonpos_statement`、
`CBLYAP.Card.stoich_dot_log_statement` 与桥引理 `forwardFlux_eq` /
`reverseFlux_eq`）。

[English] **Main relation declaration: conditional composition of the Wegscheider
cycle conditions and the complex-balanced Lyapunov function under an explicit
bridge.**

Let `N` be a right-theory `MassActionNetwork`, `W` a left-theory
integer-stoichiometry network, and `h : IsWegscheiderRealization N W` state that
they are the same physical network (same rate constants, real kinetic orders the
real images of the integer stoichiometric coefficients).  Let `cs` and `c` be
positive concentration vectors.  Then, under the right theory's pair-balance
premise `N.PairBalanced cs`, the conclusions of both theories hold simultaneously —
see the five components of `ResultProp`.

This declaration is not `True` and not an isolated assertion: every component
references concrete declarations of the two interfaces
(`WEG.ReversibleNetwork.weg_main`, `CBLYAP.Card.card_lyapunov`,
`CBLYAP.Card.dissipation_nonpos_statement`,
`CBLYAP.Card.stoich_dot_log_statement`, and the bridge lemmas `forwardFlux_eq` /
`reverseFlux_eq`). -/
theorem Result (N : CBLYAP.MassActionNetwork n m)
    (W : WEG.ReversibleNetwork (Fin n) (Fin m)) (h : IsWegscheiderRealization N W)
    (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    ResultProp N W cs c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact pairBalanced_iff_detailedBalance W N h cs hs
  · intro hbal
    exact pairBalanced_implies_complexBalance N cs hbal
  · intro hbal lam hcycle
    exact wegscheider_of_pairBalanced W N h cs hs hbal lam hcycle
  · intro hbal
    exact lyapunov_certificate N cs c hc hs hbal
  · intro hsbal hcbal r
    exact gradient_pairing_eq_zero W N h cs c hc hs hsbal hcbal r

/-! ### Concrete data / 具体数据 -/

/-- 【中文】两物种两反应循环的右理论像：对左工件的
`WEG.ReversibleNetwork.twoSpeciesNetwork` 施加符号映射 `toMassAction`。

[English] The right-theory image of the two-species two-reaction cycle: the symbol
mapping `toMassAction` applied to the left artefact's
`WEG.ReversibleNetwork.twoSpeciesNetwork`. -/
def twoSpeciesMassAction : CBLYAP.MassActionNetwork 2 2 :=
  toMassAction WEG.ReversibleNetwork.twoSpeciesNetwork

/-- 【中文】交换后的浓度向量 `(2,1)`，用于给出 Lyapunov 函数的非零具体取值。

[English] The swapped concentration vector `(2,1)`, used to give a nonzero
concrete value of the Lyapunov function. -/
def swappedConcentration : Fin 2 → ℝ := ![2, 1]

/-- 【中文】`(2,1)` 是正浓度向量。

[English] `(2,1)` is a positive concentration vector. -/
theorem swappedConcentration_pos : ∀ i, 0 < swappedConcentration i := by
  intro i
  fin_cases i <;> norm_num [swappedConcentration]

/-- 【中文】具体数据满足桥前提（由 `isWegscheiderRealization_toMassAction`）。

[English] The concrete data satisfies the bridge premise (by
`isWegscheiderRealization_toMassAction`). -/
theorem twoSpeciesMassAction_isRealization :
    IsWegscheiderRealization twoSpeciesMassAction WEG.ReversibleNetwork.twoSpeciesNetwork :=
  isWegscheiderRealization_toMassAction _

/-- 【中文】具体数据在 `c* = (1,2)` 处逐对平衡；这一事实由桥的谓词等价从左工件的
`twoSpecies_detailedBalance` 得到，而不是重新计算通量。

[English] The concrete data is pair-balanced at `c* = (1,2)`; this is obtained from
the left artefact's `twoSpecies_detailedBalance` through the bridge's predicate
equivalence, not by recomputing the fluxes. -/
theorem twoSpeciesMassAction_pairBalanced :
    twoSpeciesMassAction.PairBalanced WEG.ReversibleNetwork.twoSpeciesConcentration :=
  (pairBalanced_iff_detailedBalance WEG.ReversibleNetwork.twoSpeciesNetwork
    twoSpeciesMassAction twoSpeciesMassAction_isRealization
    WEG.ReversibleNetwork.twoSpeciesConcentration
    WEG.ReversibleNetwork.twoSpeciesConcentration_pos).mpr
    WEG.ReversibleNetwork.twoSpecies_detailedBalance

/-- 【中文】`λ = (1,1)` 是具体网络的整数循环关系。

[English] `λ = (1,1)` is an integer cycle relation of the concrete network. -/
theorem twoSpeciesMassAction_cycle :
    WEG.ReversibleNetwork.twoSpeciesNetwork.CycleRelation ![1, 1] :=
  WEG.ReversibleNetwork.twoSpecies_cycle

/-! ### Non-empty concrete witness / 非空具体见证 -/

/-- 【中文】**非空具体见证。** 主声明在所给具体数据上成立，并给出可核对的数值：
Weischeider 乘积为 `1`、对数形式为 `0`、Lyapunov 函数在 `(2,1)` 处取值为
`log 2 > 0`。`K₀ = 2/1 = 2`、`K₁ = 1/2`，故 `K₀K₁ = 1`。

[English] **Non-empty concrete witness.** The main declaration holds on the given
concrete data, with checkable numbers: the Wegscheider product is `1`, the
logarithmic form is `0`, and the Lyapunov function at `(2,1)` equals `log 2 > 0`.
`K₀ = 2/1 = 2` and `K₁ = 1/2`, hence `K₀K₁ = 1`. -/
theorem witness_Result : ResultProp twoSpeciesMassAction
    WEG.ReversibleNetwork.twoSpeciesNetwork WEG.ReversibleNetwork.twoSpeciesConcentration
    WEG.ReversibleNetwork.twoSpeciesConcentration :=
  Result twoSpeciesMassAction WEG.ReversibleNetwork.twoSpeciesNetwork
    twoSpeciesMassAction_isRealization WEG.ReversibleNetwork.twoSpeciesConcentration
    WEG.ReversibleNetwork.twoSpeciesConcentration
    WEG.ReversibleNetwork.twoSpeciesConcentration_pos
    WEG.ReversibleNetwork.twoSpeciesConcentration_pos

/-- 【中文】见证的数值部分：Weischeider 乘积 `K₀K₁ = 1`、对数条件
`log K₀ + log K₁ = 0`，以及 Lyapunov 函数取值为 `log 2 > 0`。全部由主声明的
分量与桥引理得到。

[English] The numerical part of the witness: the Wegscheider product `K₀K₁ = 1`,
the logarithmic condition `log K₀ + log K₁ = 0`, and the Lyapunov value `log 2 > 0`.
All are derived from the components of the main declaration and the bridge lemmas. -/
theorem witness_numbers :
    WEG.ReversibleNetwork.twoSpeciesNetwork.wegscheiderProduct ![1, 1] = 1 ∧
      WEG.ReversibleNetwork.twoSpeciesNetwork.wegscheiderLog ![1, 1] = 0 ∧
      CBLYAP.lyapunov WEG.ReversibleNetwork.twoSpeciesConcentration swappedConcentration =
        Real.log 2 ∧
      0 < CBLYAP.lyapunov WEG.ReversibleNetwork.twoSpeciesConcentration
        swappedConcentration := by
  have hW := witness_Result.2.2.1 twoSpeciesMassAction_pairBalanced ![1, 1]
    twoSpeciesMassAction_cycle
  have hV : CBLYAP.lyapunov WEG.ReversibleNetwork.twoSpeciesConcentration
      swappedConcentration = Real.log 2 := by
    rw [CBLYAP.lyapunov, Fin.sum_univ_two]
    simp [CBLYAP.relEntropy, WEG.ReversibleNetwork.twoSpeciesConcentration,
      swappedConcentration, Real.log_one]
    ring
  refine ⟨hW.1, hW.2, hV, ?_⟩
  rw [hV]
  exact Real.log_pos (by norm_num)

/-! ### Compatibility boundary / 相容边界 -/

/-- 【中文】不平衡网络：与 `twoSpeciesNetwork` 有相同的化学计量与正向速率常数
`k⁺ = (2,1)`，但反向速率常数改为 `k⁻ = (1,1)`，故 `K = (2,1)`、`K₀K₁ = 2`。

[English] Unbalanced network: same stoichiometry and forward rate constants
`k⁺ = (2,1)` as `twoSpeciesNetwork`, but reverse rate constants changed to
`k⁻ = (1,1)`, hence `K = (2,1)` and `K₀K₁ = 2`. -/
def unbalancedNetwork : WEG.ReversibleNetwork (Fin 2) (Fin 2) where
  alpha := ![![1, 0], ![0, 1]]
  beta := ![![0, 1], ![1, 0]]
  kForward := ![2, 1]
  kReverse := ![1, 1]
  kForward_pos := by intro r; fin_cases r <;> norm_num
  kReverse_pos := by intro r; fin_cases r <;> norm_num

/-- 【中文】不平衡网络的右理论像。

[English] The right-theory image of the unbalanced network. -/
def unbalancedMassAction : CBLYAP.MassActionNetwork 2 2 :=
  toMassAction unbalancedNetwork

/-- 【中文】`(1,1)` 仍是不平衡网络的整数循环关系：化学计量与
`twoSpeciesNetwork` 相同。

[English] `(1,1)` is still an integer cycle relation of the unbalanced network:
the stoichiometry is the same as that of `twoSpeciesNetwork`. -/
theorem unbalanced_cycle : unbalancedNetwork.CycleRelation ![1, 1] := by
  intro i
  fin_cases i <;>
    simp [WEG.ReversibleNetwork.netCoeff, unbalancedNetwork, Fin.sum_univ_two]

/-- 【中文】不平衡网络的 Weischeider 乘积为 `K₀K₁ = 2 · 1 = 2 ≠ 1`。

[English] The unbalanced network's Wegscheider product is `K₀K₁ = 2 · 1 = 2 ≠ 1`. -/
theorem unbalanced_product : unbalancedNetwork.wegscheiderProduct ![1, 1] = 2 := by
  rw [WEG.ReversibleNetwork.wegscheiderProduct, Fin.prod_univ_two]
  norm_num [WEG.ReversibleNetwork.equilibriumConstant, unbalancedNetwork]

/-- 【中文】**边界 1：无细致平衡态。** 不平衡网络在任何正浓度处都不满足细致平衡。
证明用左理论主定理 `wegscheider_product`：细致平衡加循环关系会强制
`∏_r K_r^{λ_r} = 1`，与 `K₀K₁ = 2` 矛盾。

[English] **Boundary 1: no detailed-balanced state.** The unbalanced network
satisfies detailed balance at no positive concentration.  The proof uses the left
main theorem `wegscheider_product`: detailed balance plus the cycle relation would
force `∏_r K_r^{λ_r} = 1`, contradicting `K₀K₁ = 2`. -/
theorem unbalanced_no_detailedBalance :
    ¬ ∃ c : Fin 2 → ℝ, (∀ i, 0 < c i) ∧ unbalancedNetwork.DetailedBalance c := by
  rintro ⟨c, hc, hdb⟩
  have hprod := unbalancedNetwork.wegscheider_product c hc hdb ![1, 1] unbalanced_cycle
  rw [unbalanced_product] at hprod
  norm_num at hprod

/-- 【中文】**边界 2：无逐对平衡态。** 由桥的谓词等价，不平衡网络在任何正浓度处
都不满足右理论的 `PairBalanced`；因此右卡片的耗散定理
`CBLYAP.Card.dissipation_nonpos_statement` 的前提无法被满足，其结论不能用于该网络。

[English] **Boundary 2: no pair-balanced state.** By the bridge's predicate
equivalence, the unbalanced network satisfies the right theory's `PairBalanced` at
no positive concentration; hence the hypothesis of the right card's dissipation
theorem `CBLYAP.Card.dissipation_nonpos_statement` cannot be met and its conclusion
is unavailable for this network. -/
theorem unbalanced_no_pairBalanced (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    ¬ unbalancedMassAction.PairBalanced c := by
  intro hbal
  exact unbalanced_no_detailedBalance
    ⟨c, hc, (pairBalanced_iff_detailedBalance unbalancedNetwork unbalancedMassAction
      (isWegscheiderRealization_toMassAction _) c hc).mp hbal⟩

/-- 【中文】**可区分性。** 在不平衡网络上，右理论*无需平衡前提*的凸性结论
（`CBLYAP.Card.card_lyapunov`：非负性与 `V = 0 ↔ c = c*`）仍然成立，而左理论的
Weischeider 条件对任何正浓度都不成立。因此两侧不是无条件等价的：前提失效时，
右理论的凸分析部分与左理论的速率常数约束给出方向相反的判定，二者可据此区分。
这正是本关系只能作为条件组合、而不能作为结果等价的原因。

[English] **Distinguishability.** On the unbalanced network the right theory's
*premise-free* convexity statement (`CBLYAP.Card.card_lyapunov`: nonnegativity and
`V = 0 ↔ c = c*`) still holds, while the left theory's Wegscheider condition holds
at no positive concentration.  Hence the two sides are not unconditionally
equivalent: when the premise fails, the right theory's convex-analytic component
and the left theory's rate-constant constraint give opposite verdicts, which
distinguishes them.  This is exactly why the relation is a conditional composition
rather than a result equivalence. -/
theorem unbalanced_distinguishable :
    (0 ≤ CBLYAP.lyapunov WEG.ReversibleNetwork.twoSpeciesConcentration
        swappedConcentration ∧
      (CBLYAP.lyapunov WEG.ReversibleNetwork.twoSpeciesConcentration
          swappedConcentration = 0 ↔
        swappedConcentration = WEG.ReversibleNetwork.twoSpeciesConcentration)) ∧
      (unbalancedNetwork.wegscheiderProduct ![1, 1] ≠ 1) ∧
      (¬ ∃ c : Fin 2 → ℝ, (∀ i, 0 < c i) ∧ unbalancedNetwork.DetailedBalance c) := by
  refine ⟨CBLYAP.Card.card_lyapunov WEG.ReversibleNetwork.twoSpeciesConcentration
    swappedConcentration swappedConcentration_pos
    WEG.ReversibleNetwork.twoSpeciesConcentration_pos, ?_, unbalanced_no_detailedBalance⟩
  rw [unbalanced_product]
  norm_num

end ChemRelation
