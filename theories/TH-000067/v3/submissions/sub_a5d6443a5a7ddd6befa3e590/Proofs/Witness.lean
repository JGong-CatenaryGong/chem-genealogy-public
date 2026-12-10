/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — concrete witness models / 具体见证模型.

  【中文】本文件给出四自旋轨道的见证模型，用于非平凡性检查：
  * `Witness.model`：占据 `{0,1}`、虚 `{2,3}`，轨道能
    `ε = (-1, -1/2, 1/10, 2/5)`，只有一个非零反对称化积分
    `⟨23||01⟩ = 1/20`；其 MP2 相关能为 `-1/800`，严格为负；
  * `Witness.zeroModel`：同一轨道能与占据结构，但所有积分为零；
    其 MP2 相关能为 `0`，说明非正性可以取等号；
  * `Witness.model` 的冻核变体（价集 `{0}`）相关能为 `0`；
  * 尺寸一致性定理在 `p = True` 片段分解下的具体实例。

  【English】This file provides four-spin-orbital witness models used for
  the non-triviality checks:
  * `Witness.model`: occupied `{0,1}`, virtual `{2,3}`, orbital energies
    `ε = (-1, -1/2, 1/10, 2/5)`, with a single nonzero antisymmetrized
    integral `⟨23||01⟩ = 1/20`; its MP2 correlation energy is `-1/800`,
    strictly negative;
  * `Witness.zeroModel`: the same orbital energies and occupation pattern but
    all integrals zero; its MP2 correlation energy is `0`, showing that the
    nonpositivity bound can be attained;
  * the frozen-core variant of `Witness.model` (valence set `{0}`) has
    correlation energy `0`;
  * a concrete instance of the size-consistency theorem for the fragment
    decomposition `p = True`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Proofs.EnergyBounds
import Proofs.OrderedPair
import Proofs.SizeConsistency
import Mathlib.Tactic.FinCases

open Finset
open scoped BigOperators

namespace MP2
namespace Witness

/-- 【中文】见证模型的轨道能：`ε 0 = -1`、`ε 1 = -1/2`、
`ε 2 = 1/10`、`ε 3 = 2/5`。

[English] Orbital energies of the witness model:
`ε 0 = -1`, `ε 1 = -1/2`, `ε 2 = 1/10`, `ε 3 = 2/5`. -/
noncomputable def eps (x : Fin 4) : ℝ :=
  if x = 0 then -1 else if x = 1 then -(1 / 2) else if x = 2 then (1 / 10) else (2 / 5)

/-- 【中文】`Fin 4` 上的 Kronecker delta。

[English] Kronecker delta on `Fin 4`. -/
def delta (x y : Fin 4) : ℝ := if x = y then 1 else 0

/-- 【中文】见证模型的反对称化积分：
`⟨ab||ij⟩ = (1/20) (δ_{a2}δ_{b3} - δ_{a3}δ_{b2})(δ_{i0}δ_{j1} - δ_{i1}δ_{j0})`。
只有 `⟨23||01⟩`（及其反对称伙伴）非零。

[English] Antisymmetrized integrals of the witness model:
`⟨ab||ij⟩ = (1/20) (δ_{a2}δ_{b3} - δ_{a3}δ_{b2})(δ_{i0}δ_{j1} - δ_{i1}δ_{j0})`.
Only `⟨23||01⟩` (and its antisymmetric partners) is nonzero. -/
noncomputable def eri (a b i j : Fin 4) : ℝ :=
  (1 / 20) * (delta a 2 * delta b 3 - delta a 3 * delta b 2) *
    (delta i 0 * delta j 1 - delta i 1 * delta j 0)

/-- 【中文】见证模型的占据轨道集 `{0,1}`。

[English] Occupied orbital set `{0,1}` of the witness model. -/
def occ : Finset (Fin 4) := {0, 1}

/-- 【中文】见证模型的虚轨道集 `{2,3}`。

[English] Virtual orbital set `{2,3}` of the witness model. -/
def vir : Finset (Fin 4) := {2, 3}

/-- 【中文】四自旋轨道见证模型。

[English] The four-spin-orbital witness model. -/
noncomputable def model : Model (Fin 4) where
  eps := eps
  eri := eri
  eri_swap1 := by
    intro a b i j
    simp only [eri, delta]
    ring
  eri_swap2 := by
    intro a b i j
    simp only [eri, delta]
    ring
  occ := occ
  vir := vir
  occ_disjoint_vir := by decide

/-- 【中文】见证模型满足标准能隙条件。

[English] The witness model satisfies the canonical gap condition. -/
theorem model_hasGap : model.HasGap := by
  intro i hi a ha
  simp only [model, occ, vir, Finset.mem_insert, Finset.mem_singleton] at hi ha
  rcases hi with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp [model, eps] <;> norm_num

/-- 【中文】见证模型的 MP2 相关能具体值为 `-1/800`。

[English] The MP2 correlation energy of the witness model is exactly
`-1/800`. -/
theorem model_secondOrderEnergy :
    model.secondOrderEnergy = -(1 / 800) := by
  norm_num [Model.secondOrderEnergy, model, occ, vir, eps, eri, delta,
    Model.excitationDenominator]

/-- 【中文】见证模型的有序对双激发和也等于 `-1/800`，与无序对形式一致。

[English] The ordered-pair double-excitation sum of the witness model is also
`-1/800`, agreeing with the unordered-pair form. -/
theorem model_doubleExcitationSum :
    model.doubleExcitationSum = -(1 / 800) := by
  norm_num [Model.doubleExcitationSum, model, occ, vir, eps, eri, delta,
    Model.excitationDenominator]

/-- 【中文】见证模型的 MP2 相关能严格为负，因此 `secondOrderEnergy_nonpos`
的结论非平凡。

[English] The MP2 correlation energy of the witness model is strictly
negative, so the conclusion of `secondOrderEnergy_nonpos` is non-trivial. -/
theorem model_secondOrderEnergy_neg : model.secondOrderEnergy < 0 := by
  rw [model_secondOrderEnergy]
  norm_num

/-- 【中文】见证模型的 MP2 相关能非零。

[English] The MP2 correlation energy of the witness model is nonzero. -/
theorem model_secondOrderEnergy_ne_zero : model.secondOrderEnergy ≠ 0 := by
  rw [model_secondOrderEnergy]
  norm_num

/-- 【中文】见证模型的 MP2 总能量严格低于 HF 能量。

[English] The total MP2 energy of the witness model is strictly below the HF
energy. -/
theorem model_mp2TotalEnergy_lt_hartreeFock :
    model.mp2TotalEnergy < model.hartreeFockEnergy := by
  unfold Model.mp2TotalEnergy
  rw [model_secondOrderEnergy]
  linarith

/-- 【中文】见证模型的冻核变体：把价占据集取为 `{0}`（只有一个价占据轨道），
没有二重激发，冻核相关能为 `0`。

[English] Frozen-core variant of the witness model: with valence occupied set
`{0}` (a single valence occupied orbital) there are no double excitations, so
the frozen-core correlation energy is `0`. -/
theorem model_frozenCoreEnergy :
    model.frozenCoreEnergy {0} (by decide) = 0 := by
  norm_num [Model.frozenCoreEnergy, Model.restrictOccupied, Model.secondOrderEnergy,
    model, occ, vir, eps, eri, delta, Model.excitationDenominator]

/-- 【中文】零积分模型：相同轨道能与占据结构，但所有反对称化积分为零。

[English] Zero-integral model: the same orbital energies and occupation
pattern, but all antisymmetrized integrals vanish. -/
noncomputable def zeroModel : Model (Fin 4) where
  eps := eps
  eri := fun _ _ _ _ => 0
  eri_swap1 := by intro a b i j; ring
  eri_swap2 := by intro a b i j; ring
  occ := occ
  vir := vir
  occ_disjoint_vir := by decide

/-- 【中文】零积分模型满足标准能隙条件。

[English] The zero-integral model satisfies the canonical gap condition. -/
theorem zeroModel_hasGap : zeroModel.HasGap := by
  intro i hi a ha
  simp only [zeroModel, occ, vir, Finset.mem_insert, Finset.mem_singleton] at hi ha
  rcases hi with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp [zeroModel, eps] <;> norm_num

/-- 【中文】零积分模型的 MP2 相关能为 `0`，说明非正性界可以取等号。

[English] The MP2 correlation energy of the zero-integral model is `0`,
showing that the nonpositivity bound can be attained. -/
theorem zeroModel_secondOrderEnergy : zeroModel.secondOrderEnergy = 0 := by
  norm_num [Model.secondOrderEnergy, zeroModel, occ, vir, eps,
    Model.excitationDenominator]

/-- 【中文】零积分模型的 MP2 总能量等于 HF 能量。

[English] The total MP2 energy of the zero-integral model equals the HF
energy. -/
theorem zeroModel_mp2TotalEnergy_eq_hartreeFock :
    zeroModel.mp2TotalEnergy = zeroModel.hartreeFockEnergy := by
  unfold Model.mp2TotalEnergy
  rw [zeroModel_secondOrderEnergy]
  ring

/-- 【中文】尺寸一致性定理在见证模型上的具体实例（片段分解 `p = True`）。
`True` 片段承载全部非零相关能，其补片段为空。

[English] Concrete instance of the size-consistency theorem on the witness
model (fragment decomposition `p = True`). The `True` fragment carries all
the nonzero correlation energy and its complement is empty. -/
theorem model_fragment_true :
    model.secondOrderEnergy =
      (model.fragmentModel (fun _ : Fin 4 => True)).secondOrderEnergy +
        (model.fragmentModel (fun _ : Fin 4 => ¬ True)).secondOrderEnergy :=
  model.secondOrderEnergy_eq_fragment_add (fun _ => True) (by
    intro i j a b h
    exact absurd (Or.inl ⟨trivial, trivial, trivial, trivial⟩) h)

/-- 【中文】`True` 片段的相关能仍为 `-1/800`。

[English] The correlation energy of the `True` fragment is still `-1/800`. -/
theorem model_fragment_true_energy :
    (model.fragmentModel (fun _ : Fin 4 => True)).secondOrderEnergy = -(1 / 800) := by
  norm_num [Model.fragmentModel, Model.secondOrderEnergy, model, occ, vir, eps,
    eri, delta, Model.excitationDenominator]

/-- 【中文】补片段（空片段）的相关能为 `0`。

[English] The complementary (empty) fragment has correlation energy `0`. -/
theorem model_fragment_complement_energy :
    (model.fragmentModel (fun _ : Fin 4 => ¬ True)).secondOrderEnergy = 0 := by
  simp [Model.fragmentModel, Model.secondOrderEnergy]

/-! ## Two-fragment witness / 双片段见证 -/

/-- 【中文】`Fin 8` 上的 Kronecker delta。

[English] Kronecker delta on `Fin 8`. -/
def delta8 (x y : Fin 8) : ℝ := if x = y then 1 else 0

/-- 【中文】双片段见证模型的轨道能：两个四轨道片段的谱相同，
`(-1, -1/2, 1/10, 2/5)`，分别位于 `{0,1,2,3}` 与 `{4,5,6,7}`。

[English] Orbital energies of the two-fragment witness model: the two
four-orbital fragments have the same spectrum `(-1, -1/2, 1/10, 2/5)`, on
`{0,1,2,3}` and `{4,5,6,7}` respectively. -/
noncomputable def eps8 (x : Fin 8) : ℝ :=
  if x = 0 ∨ x = 4 then -1
  else if x = 1 ∨ x = 5 then -(1 / 2)
  else if x = 2 ∨ x = 6 then (1 / 10)
  else (2 / 5)

/-- 【中文】双片段见证模型的反对称化积分：两个互不耦合的四轨道块之和，
块间积分恒为零。

[English] Antisymmetrized integrals of the two-fragment witness model: the
sum of two decoupled four-orbital blocks, with all inter-block integrals
zero. -/
noncomputable def eri8 (a b i j : Fin 8) : ℝ :=
  (1 / 20) * (delta8 a 2 * delta8 b 3 - delta8 a 3 * delta8 b 2) *
    (delta8 i 0 * delta8 j 1 - delta8 i 1 * delta8 j 0)
  + (1 / 20) * (delta8 a 6 * delta8 b 7 - delta8 a 7 * delta8 b 6) *
    (delta8 i 4 * delta8 j 5 - delta8 i 5 * delta8 j 4)

/-- 【中文】若 `δ_{x0}δ_{y1} - δ_{x1}δ_{y0} ≠ 0`，则 `x,y` 都属于低块 `< 4`。

[English] If `δ_{x0}δ_{y1} - δ_{x1}δ_{y0} ≠ 0`, then `x,y` both lie in the
low block `< 4`. -/
lemma delta_pair_support_01 {x y : Fin 8}
    (h : delta8 x 0 * delta8 y 1 - delta8 x 1 * delta8 y 0 ≠ 0) :
    x.val < 4 ∧ y.val < 4 := by
  fin_cases x <;> fin_cases y <;> simp [delta8] at h ⊢

/-- 【中文】若 `δ_{x2}δ_{y3} - δ_{x3}δ_{y2} ≠ 0`，则 `x,y` 都属于低块 `< 4`。

[English] If `δ_{x2}δ_{y3} - δ_{x3}δ_{y2} ≠ 0`, then `x,y` both lie in the
low block `< 4`. -/
lemma delta_pair_support_23 {x y : Fin 8}
    (h : delta8 x 2 * delta8 y 3 - delta8 x 3 * delta8 y 2 ≠ 0) :
    x.val < 4 ∧ y.val < 4 := by
  fin_cases x <;> fin_cases y <;> simp [delta8] at h ⊢

/-- 【中文】若 `δ_{x4}δ_{y5} - δ_{x5}δ_{y4} ≠ 0`，则 `x,y` 都属于高块 `≥ 4`。

[English] If `δ_{x4}δ_{y5} - δ_{x5}δ_{y4} ≠ 0`, then `x,y` both lie in the
high block `≥ 4`. -/
lemma delta_pair_support_45 {x y : Fin 8}
    (h : delta8 x 4 * delta8 y 5 - delta8 x 5 * delta8 y 4 ≠ 0) :
    4 ≤ x.val ∧ 4 ≤ y.val := by
  fin_cases x <;> fin_cases y <;> simp [delta8] at h ⊢

/-- 【中文】若 `δ_{x6}δ_{y7} - δ_{x7}δ_{y6} ≠ 0`，则 `x,y` 都属于高块 `≥ 4`。

[English] If `δ_{x6}δ_{y7} - δ_{x7}δ_{y6} ≠ 0`, then `x,y` both lie in the
high block `≥ 4`. -/
lemma delta_pair_support_67 {x y : Fin 8}
    (h : delta8 x 6 * delta8 y 7 - delta8 x 7 * delta8 y 6 ≠ 0) :
    4 ≤ x.val ∧ 4 ≤ y.val := by
  fin_cases x <;> fin_cases y <;> simp [delta8] at h ⊢

/-- 【中文】`eri8` 的支撑集：非零积分只可能来自全部指标位于同一片段
（低块 `< 4` 或高块 `≥ 4`）。这是尺寸一致性定理的片段解耦假设。

[English] Support of `eri8`: a nonzero integral can only come from four
indices in the same fragment (the low block `< 4` or the high block `≥ 4`).
This is the decoupling hypothesis of the size-consistency theorem. -/
lemma eri8_support (a b i j : Fin 8) (h : eri8 a b i j ≠ 0) :
    (a.val < 4 ∧ b.val < 4 ∧ i.val < 4 ∧ j.val < 4) ∨
    (4 ≤ a.val ∧ 4 ≤ b.val ∧ 4 ≤ i.val ∧ 4 ≤ j.val) := by
  simp only [eri8] at h
  by_cases hAB : (delta8 a 2 * delta8 b 3 - delta8 a 3 * delta8 b 2) *
      (delta8 i 0 * delta8 j 1 - delta8 i 1 * delta8 j 0) = 0
  · right
    have hCD : (delta8 a 6 * delta8 b 7 - delta8 a 7 * delta8 b 6) *
        (delta8 i 4 * delta8 j 5 - delta8 i 5 * delta8 j 4) ≠ 0 := by
      intro hCD
      apply h
      calc
        1 / 20 * (delta8 a 2 * delta8 b 3 - delta8 a 3 * delta8 b 2) *
              (delta8 i 0 * delta8 j 1 - delta8 i 1 * delta8 j 0) +
            1 / 20 * (delta8 a 6 * delta8 b 7 - delta8 a 7 * delta8 b 6) *
              (delta8 i 4 * delta8 j 5 - delta8 i 5 * delta8 j 4)
            = 1 / 20 * ((delta8 a 2 * delta8 b 3 - delta8 a 3 * delta8 b 2) *
                (delta8 i 0 * delta8 j 1 - delta8 i 1 * delta8 j 0)) +
              1 / 20 * ((delta8 a 6 * delta8 b 7 - delta8 a 7 * delta8 b 6) *
                (delta8 i 4 * delta8 j 5 - delta8 i 5 * delta8 j 4)) := by ring
        _ = 0 := by rw [hAB, hCD]; ring
    obtain ⟨hC, hD⟩ := mul_ne_zero_iff.mp hCD
    obtain ⟨ha, hb⟩ := delta_pair_support_67 hC
    obtain ⟨hi, hj⟩ := delta_pair_support_45 hD
    exact ⟨ha, hb, hi, hj⟩
  · left
    obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hAB
    obtain ⟨ha, hb⟩ := delta_pair_support_23 hA
    obtain ⟨hi, hj⟩ := delta_pair_support_01 hB
    exact ⟨ha, hb, hi, hj⟩

/-- 【中文】双片段见证模型的占据集 `{0,1,4,5}`。

[English] Occupied set `{0,1,4,5}` of the two-fragment witness model. -/
def occ8 : Finset (Fin 8) := {0, 1, 4, 5}

/-- 【中文】双片段见证模型的虚集 `{2,3,6,7}`。

[English] Virtual set `{2,3,6,7}` of the two-fragment witness model. -/
def vir8 : Finset (Fin 8) := {2, 3, 6, 7}

/-- 【中文】双片段见证模型：两个互不耦合的四轨道 MP2 片段。

[English] Two-fragment witness model: two decoupled four-orbital MP2
fragments. -/
noncomputable def model8 : Model (Fin 8) where
  eps := eps8
  eri := eri8
  eri_swap1 := by intro a b i j; simp only [eri8, delta8]; ring
  eri_swap2 := by intro a b i j; simp only [eri8, delta8]; ring
  occ := occ8
  vir := vir8
  occ_disjoint_vir := by decide

/-- 【中文】双片段见证模型满足标准能隙条件。

[English] The two-fragment witness model satisfies the canonical gap
condition. -/
theorem model8_hasGap : model8.HasGap := by
  intro i hi a ha
  simp only [model8, occ8, vir8, Finset.mem_insert, Finset.mem_singleton] at hi ha
  rcases hi with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;>
    simp [model8, eps8] <;> norm_num

/-- 【中文】双片段见证模型的 MP2 相关能具体值为 `-1/400`（两个片段各贡献
`-1/800`）。

[English] The MP2 correlation energy of the two-fragment witness model is
exactly `-1/400` (each fragment contributes `-1/800`). -/
theorem model8_secondOrderEnergy : model8.secondOrderEnergy = -(1 / 400) := by
  norm_num [Model.secondOrderEnergy, model8, occ8, vir8, eps8, eri8, delta8,
    Model.excitationDenominator]

/-- 【中文】低片段（`p x := x.val < 4`）的 MP2 相关能为 `-1/800`。

[English] The MP2 correlation energy of the low fragment
(`p x := x.val < 4`) is `-1/800`. -/
theorem model8_fragment_low_energy :
    (model8.fragmentModel (fun x : Fin 8 => x.val < 4)).secondOrderEnergy = -(1 / 800) := by
  have h : (model8.fragmentModel (fun x : Fin 8 => x.val < 4)).secondOrderEnergy =
      (1 / 4) * (∑ i ∈ occ8.filter (fun x : Fin 8 => x.val < 4),
        ∑ j ∈ occ8.filter (fun x : Fin 8 => x.val < 4),
        ∑ a ∈ vir8.filter (fun x : Fin 8 => x.val < 4),
        ∑ b ∈ vir8.filter (fun x : Fin 8 => x.val < 4),
          (eri8 a b i j) ^ 2 / Model.excitationDenominator model8 i j a b) := rfl
  rw [h]
  have hocc : occ8.filter (fun x : Fin 8 => x.val < 4) = {0, 1} := by decide
  have hvir : vir8.filter (fun x : Fin 8 => x.val < 4) = {2, 3} := by decide
  rw [hocc, hvir]
  norm_num [model8, eps8, eri8, delta8, Model.excitationDenominator]

/-- 【中文】高片段（`p x := ¬x.val < 4`）的 MP2 相关能为 `-1/800`。

[English] The MP2 correlation energy of the high fragment
(`p x := ¬x.val < 4`) is `-1/800`. -/
theorem model8_fragment_high_energy :
    (model8.fragmentModel (fun x : Fin 8 => ¬ x.val < 4)).secondOrderEnergy = -(1 / 800) := by
  have h : (model8.fragmentModel (fun x : Fin 8 => ¬ x.val < 4)).secondOrderEnergy =
      (1 / 4) * (∑ i ∈ occ8.filter (fun x : Fin 8 => ¬ x.val < 4),
        ∑ j ∈ occ8.filter (fun x : Fin 8 => ¬ x.val < 4),
        ∑ a ∈ vir8.filter (fun x : Fin 8 => ¬ x.val < 4),
        ∑ b ∈ vir8.filter (fun x : Fin 8 => ¬ x.val < 4),
          (eri8 a b i j) ^ 2 / Model.excitationDenominator model8 i j a b) := rfl
  rw [h]
  have hocc : occ8.filter (fun x : Fin 8 => ¬ x.val < 4) = {4, 5} := by decide
  have hvir : vir8.filter (fun x : Fin 8 => ¬ x.val < 4) = {6, 7} := by decide
  rw [hocc, hvir]
  norm_num [model8, eps8, eri8, delta8, Model.excitationDenominator]

/-- 【中文】尺寸一致性在一个真正双片段的见证模型上的实例：
总相关能 `-1/400` 等于两个片段相关能 `-1/800 + -1/800`。

[English] An instance of size consistency on a genuinely two-fragment witness
model: the total correlation energy `-1/400` equals the sum of the two
fragment correlation energies `-1/800 + -1/800`. -/
theorem model8_fragment_add :
    model8.secondOrderEnergy =
      (model8.fragmentModel (fun x : Fin 8 => x.val < 4)).secondOrderEnergy +
        (model8.fragmentModel (fun x : Fin 8 => ¬ x.val < 4)).secondOrderEnergy := by
  apply model8.secondOrderEnergy_eq_fragment_add
  intro i j a b h
  by_contra hne
  have hs := eri8_support a b i j hne
  apply h
  rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h3, h4, h1, h2⟩
  · exact Or.inr ⟨not_lt.mpr h3, not_lt.mpr h4, not_lt.mpr h1, not_lt.mpr h2⟩


end Witness
end MP2
