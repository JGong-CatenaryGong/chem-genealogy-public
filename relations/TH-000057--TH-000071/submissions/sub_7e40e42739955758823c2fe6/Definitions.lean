/-
  ChemRelation — bridge definitions for the relation between
  TH-000057 Koopmans' Theorem and TH-000071 Electron Density and the
  Electrostatic (Feynman) Theorem.

  【中文】本文件定义两侧接口之间的共享模型与符号映射。候选空间是“冻结轨道
  单 Slater 行列式”模型：左端的占据数 `n_i = 1` 对应右端行列式中被占据的
  自旋轨道，左端的轨道指标 `k` 与右端被移除的轨道密度 `|φ_k|²` 使用同一个
  指标。所有非平凡的桥前提都在这里作为结构字段显式给出，而不是公理。

  【English】This file defines the shared model and symbol mapping between the
  two interfaces.  The candidate space is the frozen-orbital single-Slater-
  determinant model: the left occupation numbers `n_i = 1` correspond to the
  occupied spin orbitals of the right determinant, and the left orbital index
  `k` is the same index as the orbital density `|φ_k|²` removed on the right.
  Every nontrivial bridge premise is an explicit structure field, never an
  axiom.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ChemRelation

/-- 【中文】冻结轨道单行列式模型，参数 `m` 使中性体系有 `m + 2` 个占据
自旋轨道（因此离子有 `m + 1` 个）。`μ` 是单粒子测度，`φ` 是正交归一的
占据自旋轨道，`W` 是左端同一行列式的 HF 积分数据。`W` 与 `φ` 描述同一个
物理态这一事实是桥前提 `B1`，作为显式字段保留。

[English] Frozen-orbital single-determinant model.  The parameter `m` gives
`m + 2` occupied spin orbitals in the neutral system (so the ion has `m + 1`).
`μ` is the one-particle measure, `φ` the orthonormal occupied spin orbitals,
and `W` the left endpoint's HF integral data for the same determinant.  The
fact that `W` and `φ` describe the same physical state is bridge premise `B1`,
kept as an explicit field. -/
structure FrozenSingleDeterminant where
  /-- Number parameter: the neutral determinant has `m + 2` occupied orbitals. -/
  m : ℕ
  /-- One-particle measure used by the Slater determinant. -/
  μ : Measure EDEN.Point
  /-- The one-particle measure is sigma-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- Occupied orthonormal spin orbitals of the neutral determinant. -/
  φ : Fin (m + 2) → EDEN.Point → ℂ
  /-- Integrability of every orbital overlap product. -/
  hint : ∀ i j, Integrable (fun x => conj (φ i x) * φ j x) μ
  /-- Orthonormality of the occupied spin orbitals. -/
  hov : ∀ i j, (∫ x, conj (φ i x) * φ j x ∂μ) =
    if i = j then (1 : ℂ) else 0
  /-- Left endpoint HF integral data of the same determinant (bridge premise B1). -/
  W : Koopmans.OrbitalIntegrals (Fin (m + 2))

namespace FrozenSingleDeterminant

/-- 【中文】中性参考行列式的占据数：每个自旋轨道都占据，`n_i = 1`。

[English] Occupation vector of the neutral reference determinant: every spin
orbital is occupied, `n_i = 1`. -/
def neutralOccupation (M : FrozenSingleDeterminant) : Fin (M.m + 2) → ℝ :=
  fun _ => 1

/-- 【中文】`neutralOccupation` 是合法的闭壳层占据向量。

[English] `neutralOccupation` is a legal closed-shell occupation vector. -/
theorem neutralOccupation_isOccupation (M : FrozenSingleDeterminant) :
    Koopmans.IsOccupation M.neutralOccupation :=
  fun _ => Or.inr rfl

/-- 【中文】中性参考行列式中每个自旋轨道都占据。

[English] Every spin orbital is occupied in the neutral reference determinant. -/
theorem neutralOccupation_isOccupied (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) : Koopmans.IsOccupied M.neutralOccupation k :=
  rfl

/-- 【中文】中性体系的电子数等于占据数之和。

[English] The electron number of the neutral system is the sum of the
occupation numbers. -/
theorem sum_neutralOccupation (M : FrozenSingleDeterminant) :
    (∑ i : Fin (M.m + 2), M.neutralOccupation i) = (M.m + 2 : ℝ) := by
  simp [neutralOccupation]

/-- 【中文】右端 `slater_density_from_orbitals` 的未归一化行列式密度：
`N * ∫ |det|² / N!`，其中 `N = m + 2`。

[English] The unnormalised determinant density from the right endpoint's
`slater_density_from_orbitals`: `N * ∫ |det|² / N!` with `N = m + 2`. -/
noncomputable def slaterDensity (M : FrozenSingleDeterminant)
    (x : EDEN.Point) : ℝ :=
  ((M.m + 2 : ℕ) : ℝ) *
      (∫ y : Fin (M.m + 1) → EDEN.Point,
        Complex.normSq (EDEN.orbitalMatrix M.φ x y).det
        ∂Measure.pi (fun _ => M.μ)) /
    ((M.m + 2).factorial : ℝ)

/-- 【中文】右端归一化 Slater 行列式波函数：未归一化行列式除以 `√(N!)`。

[English] The right endpoint's normalised Slater-determinant wavefunction:
the unnormalised determinant divided by `√(N!)`. -/
noncomputable def normalizedNeutralWavefunction (M : FrozenSingleDeterminant) :
    EDEN.Point × (Fin (M.m + 1) → EDEN.Point) → ℂ :=
  fun z =>
    ((Real.sqrt ((M.m + 2).factorial : ℝ) : ℂ)⁻¹) *
      (EDEN.orbitalMatrix M.φ z.1 z.2).det

/-- 【中文】把左端轨道 `k` 移去后，离子行列式使用的 `m + 1` 个轨道：
用 `Fin.succAbove k` 枚举除 `k` 之外的全部指标。

[English] The `m + 1` orbitals of the ion determinant after removing the
left orbital `k`: `Fin.succAbove k` enumerates all indices except `k`. -/
def ionOrbitals (M : FrozenSingleDeterminant) (k : Fin (M.m + 2)) :
    Fin (M.m + 1) → EDEN.Point → ℂ :=
  fun i => M.φ (Fin.succAbove k i)

/-- 【中文】离子行列式的未归一化密度（`m + 1` 个电子）。

[English] The unnormalised density of the ion determinant (`m + 1` electrons). -/
noncomputable def ionSlaterDensity (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) (x : EDEN.Point) : ℝ :=
  ((M.m + 1 : ℕ) : ℝ) *
      (∫ y : Fin M.m → EDEN.Point,
        Complex.normSq (EDEN.orbitalMatrix (M.ionOrbitals k) x y).det
        ∂Measure.pi (fun _ => M.μ)) /
    ((M.m + 1).factorial : ℝ)

/-- 【中文】离子归一化 Slater 行列式波函数。

[English] The normalised Slater-determinant wavefunction of the ion. -/
noncomputable def normalizedIonWavefunction (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) :
    EDEN.Point × (Fin M.m → EDEN.Point) → ℂ :=
  fun z =>
    ((Real.sqrt ((M.m + 1).factorial : ℝ) : ℂ)⁻¹) *
      (EDEN.orbitalMatrix (M.ionOrbitals k) z.1 z.2).det

end FrozenSingleDeterminant

end ChemRelation
