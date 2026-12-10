/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — main statements / 主定理.

  【中文】本文件汇总 MP2 理论卡片的主要形式化结果：
  * `secondOrderEnergy_eq_doubleExcitationSum`：无序对（四分之一求和）形式的
    二级相关能等于卡片中的有序对双激发求和；
  * `secondOrderEnergy_nonpos`：在标准能隙条件下 MP2 相关能非正；
  * `mp2TotalEnergy_le_hartreeFock`：MP2 总能量不高于 HF 能量（非变分性）；
  * `secondOrderEnergy_eq_fragment_add`：MP2 相关能对非耦合片段可加
    （尺寸一致性）；
  * `frozenCoreEnergy_nonpos` 与 `frozenCoreEnergy_eq_of_agrees_on_valence`：
    冻核 MP2(FC) 相关能非正，且只依赖价占据轨道与虚轨道数据；
  * `perturbationInterface_approxEnergy_one`：共享 kernel 微扰接口在 `λ = 1`
    处给出 MP2 总能量；
  * `mp2_main`：把二级公式、kernel 桥接、非正性与非变分性组合为一个主定理。

  这些结果只覆盖卡片明确陈述的有限维代数模型；不声称从 N 电子
  Hilbert 空间或二次量子化 Hamiltonian 推导 Slater–Condon 规则，也不声称
  MP2 数值精度、计算成本或冻核选择的物理最优性。

  【English】This file collects the main formalized results of the MP2 theory
  card:
  * `secondOrderEnergy_eq_doubleExcitationSum`: the second-order correlation
    energy in unordered-pair (quarter-sum) form equals the card's
    ordered-pair double-excitation sum;
  * `secondOrderEnergy_nonpos`: under the canonical gap condition the MP2
    correlation energy is nonpositive;
  * `mp2TotalEnergy_le_hartreeFock`: the total MP2 energy is at most the HF
    energy (nonvariational character);
  * `secondOrderEnergy_eq_fragment_add`: the MP2 correlation energy is
    additive over decoupled fragments (size consistency);
  * `frozenCoreEnergy_nonpos` and `frozenCoreEnergy_eq_of_agrees_on_valence`:
    the frozen-core MP2(FC) correlation energy is nonpositive and depends only
    on valence occupied and virtual data;
  * `perturbationInterface_approxEnergy_one`: the shared kernel perturbation
    interface at `λ = 1` gives the total MP2 energy;
  * `mp2_main`: the second-order formula, kernel bridge, nonpositivity and
    nonvariational bound combined into one main theorem.

  These results cover only the finite-dimensional algebraic model explicitly
  stated by the card; they do not claim a derivation of the Slater–Condon
  rules from an N-electron Hilbert space or a second-quantized Hamiltonian,
  nor do they claim numerical accuracy, computational cost, or physical
  optimality of the frozen-core choice.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Proofs.EnergyBounds
import Proofs.OrderedPair
import Proofs.SizeConsistency
import Proofs.FrozenCore
import Proofs.Witness

open Finset
open scoped BigOperators

namespace MP2
namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】**MP2 主定理。** 设 `M` 是有限维 MP2 模型，指标类型带线性序，
且满足标准能隙条件（所有占据轨道能严格低于所有虚轨道能）。则：

1. 二级（MP2）相关能的无序对（四分之一求和）形式等于卡片中的有序对
   双激发求和 `∑_{i<j}∑_{a<b} |⟨ab||ij⟩|²/Δ`；
2. 共享 kernel 的微扰接口 `PerturbationInterface` 在 `λ = 1` 处给出
   MP2 总能量 `E⁰ + E¹ + E²`；
3. MP2 相关能非正，`E² ≤ 0`；
4. MP2 总能量不高于 HF 能量，`E_MP2 ≤ E_HF`。

[English] **MP2 main theorem.** Let `M` be a finite-dimensional MP2 model
whose index type carries a linear order and which satisfies the canonical gap
condition (every occupied orbital energy is strictly below every virtual
orbital energy). Then:

1. the second-order (MP2) correlation energy in unordered-pair (quarter-sum)
   form equals the card's ordered-pair double-excitation sum
   `∑_{i<j}∑_{a<b} |⟨ab||ij⟩|²/Δ`;
2. the shared kernel perturbation interface `PerturbationInterface` at
   `λ = 1` gives the total MP2 energy `E⁰ + E¹ + E²`;
3. the MP2 correlation energy is nonpositive, `E² ≤ 0`;
4. the total MP2 energy is at most the HF energy, `E_MP2 ≤ E_HF`. -/
theorem mp2_main (M : Model ι) [LinearOrder ι] (hgap : M.HasGap) :
    M.secondOrderEnergy = M.doubleExcitationSum ∧
      M.perturbationInterface.approxEnergy 1 = M.mp2TotalEnergy ∧
      M.secondOrderEnergy ≤ 0 ∧
      M.mp2TotalEnergy ≤ M.hartreeFockEnergy :=
  ⟨M.secondOrderEnergy_eq_doubleExcitationSum,
    M.perturbationInterface_approxEnergy_one,
    M.secondOrderEnergy_nonpos hgap,
    M.mp2TotalEnergy_le_hartreeFock hgap⟩

end Model
end MP2
