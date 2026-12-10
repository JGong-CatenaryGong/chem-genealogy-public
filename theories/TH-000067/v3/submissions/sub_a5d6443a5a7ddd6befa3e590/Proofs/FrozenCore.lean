/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — frozen-core MP2 / 冻核 MP2(FC).

  【中文】本文件形式化冻核 MP2(FC) 的两条性质：
  * `frozenCoreEnergy_nonpos`：在价占据轨道的能隙条件下，冻核相关能非正；
  * `frozenCoreEnergy_eq_of_agrees_on_valence`：冻核相关能只依赖价占据轨道与
    虚轨道上的数据；两个模型只要在价轨道能、虚轨道能以及
    `val × val × vir × vir` 上的反对称化积分一致，冻核相关能就相同。
    因此核心（冻结核）轨道的能量与积分不进入 MP2(FC)。

  【English】This file formalizes two properties of frozen-core MP2(FC):
  * `frozenCoreEnergy_nonpos`: under the valence gap condition the frozen-core
    correlation energy is nonpositive;
  * `frozenCoreEnergy_eq_of_agrees_on_valence`: the frozen-core correlation
    energy depends only on valence occupied and virtual data; two models with
    the same valence orbital energies, virtual orbital energies, and
    antisymmetrized integrals on `val × val × vir × vir` have the same
    frozen-core energy. Hence core (frozen) orbital energies and integrals do
    not enter MP2(FC).

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Proofs.EnergyBounds

open Finset
open scoped BigOperators

namespace MP2
namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】在价占据轨道的能隙条件下，冻核 MP2(FC) 相关能非正。

[English] Under the valence gap condition, the frozen-core MP2(FC)
correlation energy is nonpositive. -/
theorem frozenCoreEnergy_nonpos (M : Model ι) (val : Finset ι) (hval : val ⊆ M.occ)
    (hgap : ∀ i ∈ val, ∀ a ∈ M.vir, M.eps i < M.eps a) :
    M.frozenCoreEnergy val hval ≤ 0 :=
  (M.restrictOccupied val hval).secondOrderEnergy_nonpos hgap

/-- 【中文】冻核相关能只依赖价占据轨道与虚轨道数据。设两个模型 `M`、`M'`
有相同的虚轨道集、在 `val` 与 `vir` 上相同的轨道能、以及在
`val × val × vir × vir` 上相同的反对称化积分，则它们的冻核相关能相等。
核心占据轨道（`occ \ val`）上的任何数据都不影响结论。

[English] The frozen-core correlation energy depends only on valence occupied
and virtual data. If two models `M` and `M'` have the same virtual set, the
same orbital energies on `val` and `vir`, and the same antisymmetrized
integrals on `val × val × vir × vir`, then their frozen-core correlation
energies coincide. Any data on the core occupied orbitals (`occ \ val`) is
irrelevant to the conclusion. -/
theorem frozenCoreEnergy_eq_of_agrees_on_valence
    (M M' : Model ι) (val : Finset ι)
    (hval : val ⊆ M.occ) (hval' : val ⊆ M'.occ)
    (hvir : M'.vir = M.vir)
    (heps_val : ∀ i ∈ val, M'.eps i = M.eps i)
    (heps_vir : ∀ a ∈ M.vir, M'.eps a = M.eps a)
    (heri : ∀ i ∈ val, ∀ j ∈ val, ∀ a ∈ M.vir, ∀ b ∈ M.vir,
      M'.eri a b i j = M.eri a b i j) :
    M'.frozenCoreEnergy val hval' = M.frozenCoreEnergy val hval := by
  have hM : M.frozenCoreEnergy val hval =
      (1 / 4) * (∑ i ∈ val, ∑ j ∈ val, ∑ a ∈ M.vir, ∑ b ∈ M.vir,
        (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b) := rfl
  have hM' : M'.frozenCoreEnergy val hval' =
      (1 / 4) * (∑ i ∈ val, ∑ j ∈ val, ∑ a ∈ M'.vir, ∑ b ∈ M'.vir,
        (M'.eri a b i j) ^ 2 / M'.excitationDenominator i j a b) := rfl
  rw [hM, hM', hvir]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [heri i hi j hj a ha b hb]
  unfold excitationDenominator
  rw [heps_val i hi, heps_val j hj, heps_vir a ha, heps_vir b hb]

end Model
end MP2
