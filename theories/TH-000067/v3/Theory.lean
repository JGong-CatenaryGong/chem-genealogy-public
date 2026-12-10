/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — root module and axiom audit / 根模块与公理审计.

  【中文】本工件形式化 Møller–Plesset 二阶微扰论（MP2）的有限维代数模型：
  * 未微扰 Hamiltonian 为 Fock 算符之和的谱表示
    `E⁰ = ∑_{i∈occ} ε_i`，涨落势的一级修正
    `E¹ = -½ ∑_{ij∈occ} ⟨ij||ij⟩` 把 `E⁰` 化为 HF 能量 `E_HF = E⁰ + E¹`；
  * 主要相关修正为二级（MP2）相关能。工件用无序对（四分之一求和）形式
    定义 `E²`，并证明它在反对称化积分下等于卡片中的有序对双激发求和
    `∑_{i<j}∑_{a<b} |⟨ab||ij⟩|²/(ε_i+ε_j-ε_a-ε_b)`；
  * MP2 相关能在标准能隙条件下非正，MP2 总能量不高于 HF 能量
    （非变分性的定量表现）；
  * MP2 相关能对非耦合片段可加（尺寸一致性）；
  * 冻核 MP2(FC) 相关能非正且只依赖价占据轨道与虚轨道数据
    （只关联价电子）；
  * 通过共享 kernel 的 `PerturbationInterface` 桥接 Rayleigh–Schrödinger
    展开，`approxEnergy 1 = E_HF + E²`；
  * 四自旋轨道见证模型给出 `E² = -1/800 < 0`，零积分模型给出 `E² = 0`。

  未声称的内容：不从 N 电子 Hilbert 空间或二次量子化 Hamiltonian 推导
  Slater–Condon 规则；不声称 MP2 的数值精度、计算成本、基组完备性、
  冻核选择的物理最优性，也不声称非变分性等价于“总能量高于真实基态”。
  主定理只在显式声明的有限维代数模型与标准能隙条件下成立。

  【English】This artifact formalizes the finite-dimensional algebraic model
  of second-order Møller–Plesset perturbation theory (MP2):
  * the unperturbed Hamiltonian is the spectral representation of the sum of
    Fock operators, `E⁰ = ∑_{i∈occ} ε_i`, and the first-order correction of
    the fluctuation potential, `E¹ = -½ ∑_{ij∈occ} ⟨ij||ij⟩`, turns `E⁰`
    into the HF energy `E_HF = E⁰ + E¹`;
  * the leading correlation correction is the second-order (MP2)
    correlation energy. The artifact defines `E²` in unordered-pair
    (quarter-sum) form and proves that, for antisymmetrized integrals, it
    equals the card's ordered-pair double-excitation sum
    `∑_{i<j}∑_{a<b} |⟨ab||ij⟩|²/(ε_i+ε_j-ε_a-ε_b)`;
  * under the canonical gap condition the MP2 correlation energy is
    nonpositive and the total MP2 energy is at most the HF energy (the
    quantitative manifestation of the nonvariational character);
  * the MP2 correlation energy is additive over decoupled fragments (size
    consistency);
  * the frozen-core MP2(FC) correlation energy is nonpositive and depends
    only on valence occupied and virtual data (only valence electrons are
    correlated);
  * the shared kernel `PerturbationInterface` bridges the
    Rayleigh–Schrödinger expansion, `approxEnergy 1 = E_HF + E²`;
  * a four-spin-orbital witness model gives `E² = -1/800 < 0`, and a
    zero-integral model gives `E² = 0`.

  Not claimed: no derivation of the Slater–Condon rules from an N-electron
  Hilbert space or a second-quantized Hamiltonian; no claim about numerical
  accuracy, computational cost, basis-set completeness, or physical
  optimality of the frozen-core choice; and no claim that nonvariationality
  is equivalent to the total energy lying above the true ground state. The
  main theorems hold only in the explicitly declared finite-dimensional
  algebraic model and under the canonical gap condition.

  Module layout / 模块结构:
  * `Definitions.lean` — orbital data, model, energies, kernel interface,
    ordered-pair form, frozen core, fragment model;
  * `Proofs/Summation.lean` — finite-sum lemmas;
  * `Proofs/OrderedPair.lean` — unordered-pair vs ordered-pair form;
  * `Proofs/EnergyBounds.lean` — energy bounds and kernel bridge;
  * `Proofs/SizeConsistency.lean` — fragment additivity;
  * `Proofs/FrozenCore.lean` — frozen-core MP2(FC);
  * `Proofs/Witness.lean` — concrete witness and zero models;
  * `Statements.lean` — bundled main theorem;
  * `Proofs.lean` — proof aggregation;
  * `Theory.lean` — this root module and the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
import Proofs

/-! Axiom audit of the primary declaration and its supporting theorems.
The expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms MP2.Model.mp2_main
#print axioms MP2.Model.secondOrderEnergy_eq_doubleExcitationSum
#print axioms MP2.Model.secondOrderEnergy_nonpos
#print axioms MP2.Model.mp2TotalEnergy_le_hartreeFock
#print axioms MP2.Model.perturbationInterface_approxEnergy_one
#print axioms MP2.Model.secondOrderEnergy_eq_fragment_add
#print axioms MP2.Model.frozenCoreEnergy_nonpos
#print axioms MP2.Model.frozenCoreEnergy_eq_of_agrees_on_valence
#print axioms MP2.Witness.model_secondOrderEnergy
#print axioms MP2.Witness.model_doubleExcitationSum
#print axioms MP2.Witness.model_secondOrderEnergy_neg
#print axioms MP2.Witness.model_mp2TotalEnergy_lt_hartreeFock
#print axioms MP2.Witness.model_frozenCoreEnergy
#print axioms MP2.Witness.zeroModel_secondOrderEnergy
#print axioms MP2.Witness.zeroModel_mp2TotalEnergy_eq_hartreeFock
#print axioms MP2.Witness.model_fragment_true
#print axioms MP2.Witness.model_fragment_true_energy
#print axioms MP2.Witness.model_fragment_complement_energy
#print axioms MP2.Witness.model8_secondOrderEnergy
#print axioms MP2.Witness.model8_fragment_low_energy
#print axioms MP2.Witness.model8_fragment_high_energy
#print axioms MP2.Witness.model8_fragment_add
#print axioms MP2.Witness.model8_hasGap
