/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — energy bounds and kernel bridge / 能量界与共享 kernel 桥接.

  【中文】本文件证明 MP2 能量的基本界与 kernel 桥接：
  * `hartreeFockEnergy_eq_zeroth_add_first`：`E_HF = E⁰ + E¹`（一级修正把
    未微扰能量变为 HF 能量）；
  * `perturbationInterface_approxEnergy_one`：共享 kernel 的
    `PerturbationInterface.approxEnergy` 在 `λ = 1` 处给出
    `E_HF + E²`；
  * `secondOrderEnergy_nonpos`：在标准能隙条件下二级相关能非正
    （MP2 非变分性的定量内容）；
  * `mp2TotalEnergy_le_hartreeFock`：MP2 总能量不高于 HF 能量。

  【English】This file proves the basic energy bounds and the kernel bridge:
  * `hartreeFockEnergy_eq_zeroth_add_first`: `E_HF = E⁰ + E¹` (the
    first-order correction turns the unperturbed energy into the HF energy);
  * `perturbationInterface_approxEnergy_one`: the shared kernel
    `PerturbationInterface.approxEnergy` at `λ = 1` gives `E_HF + E²`;
  * `secondOrderEnergy_nonpos`: under the canonical gap condition the
    second-order correlation energy is nonpositive (the quantitative content
    of MP2's nonvariational character);
  * `mp2TotalEnergy_le_hartreeFock`: the total MP2 energy is at most the HF
    energy.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions

open ChemLean.Kernel
open Finset
open scoped BigOperators

namespace MP2
namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】Hartree–Fock 能量按定义等于未微扰能量加一级修正：
`E_HF = E⁰ + E¹`。这就是卡片中“一级修正把未微扰能量化为 Hartree–Fock 能量”。

[English] The Hartree–Fock energy is by definition the unperturbed energy
plus the first-order correction: `E_HF = E⁰ + E¹`. This is the card's
statement that the first-order correction converts the unperturbed energy
into the Hartree–Fock energy. -/
theorem hartreeFockEnergy_eq_zeroth_add_first (M : Model ι) :
    M.hartreeFockEnergy = M.zerothOrderEnergy + M.firstOrderEnergy := rfl

/-- 【中文】共享 kernel 的微扰接口在 `λ = 1` 处给出 MP2 总能量：
`approxEnergy 1 = E⁰ + E¹ + E² = E_HF + E²`。

[English] The shared kernel perturbation interface at `λ = 1` gives the
total MP2 energy: `approxEnergy 1 = E⁰ + E¹ + E² = E_HF + E²`. -/
theorem perturbationInterface_approxEnergy_one (M : Model ι) :
    M.perturbationInterface.approxEnergy 1 = M.mp2TotalEnergy := by
  simp [perturbationInterface, PerturbationInterface.approxEnergy, mp2TotalEnergy,
    hartreeFockEnergy]

/-- 【中文】二级（MP2）相关能在标准能隙条件下非正：
`E² = ¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|²/Δ_{ij}^{ab} ≤ 0`，
因为每个分母严格为负、每个分子非负。

[English] The second-order (MP2) correlation energy is nonpositive under the
canonical gap condition:
`E² = ¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|²/Δ_{ij}^{ab} ≤ 0`,
because every denominator is strictly negative and every numerator is
nonnegative. -/
theorem secondOrderEnergy_nonpos (M : Model ι) (hgap : M.HasGap) :
    M.secondOrderEnergy ≤ 0 := by
  unfold secondOrderEnergy
  have h1 : ∀ i ∈ M.occ,
      (∑ j ∈ M.occ, ∑ a ∈ M.vir, ∑ b ∈ M.vir,
        (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b) ≤ 0 := by
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    apply Finset.sum_nonpos
    intro a ha
    apply Finset.sum_nonpos
    intro b hb
    exact M.doubleExcitationTerm_nonpos hgap hi hj ha hb
  have h2 : (∑ i ∈ M.occ, ∑ j ∈ M.occ, ∑ a ∈ M.vir, ∑ b ∈ M.vir,
      (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b) ≤ 0 :=
    Finset.sum_nonpos h1
  have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
  nlinarith

/-- 【中文】MP2 总能量不高于 Hartree–Fock 能量：`E_MP2 = E_HF + E² ≤ E_HF`。
这就是 MP2 非变分性在本模型中的定量表现。

[English] The total MP2 energy is at most the Hartree–Fock energy:
`E_MP2 = E_HF + E² ≤ E_HF`. This is the quantitative manifestation of MP2's
nonvariational character in the present model. -/
theorem mp2TotalEnergy_le_hartreeFock (M : Model ι) (hgap : M.HasGap) :
    M.mp2TotalEnergy ≤ M.hartreeFockEnergy := by
  unfold mp2TotalEnergy
  have h := M.secondOrderEnergy_nonpos hgap
  linarith

end Model
end MP2
