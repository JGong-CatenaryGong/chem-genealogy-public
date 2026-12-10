/-
  Theory TH-000069 — Coupled-Cluster Intermediate Normalization
  Definitions module.

  The card fixes the following objects.  A normalized reference determinant
  `Φ₀` is the reference state, the coupled-cluster wavefunction is
  `Ψ_CC = e^{T̂} Φ₀` with `T̂ = T̂₁ + T̂₂ + ⋯`, and every term of `T̂` generates
  at least one excitation.  Excited determinants are orthogonal to `Φ₀`, so
  `⟨Φ₀|T̂^k|Φ₀⟩ = 0` for every `k ≥ 1`, and therefore
  `⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|Φ₀⟩ = 1`.  In general `⟨Ψ_CC|Ψ_CC⟩ ≠ 1` because the norms
  of the excited determinants need not vanish.  The result holds for
  untruncated and for excitation-truncated cluster operators under the same
  reference and phase conventions.

  This module supplies the model data:

  * `CCNORM.excitedSpace` — the excited-determinant subspace, i.e. the
    orthogonal complement of `Φ₀`;
  * `CCNORM.IsExcitationOperator` — the rank-raising ("generates at least one
    excitation") condition on a cluster term;
  * `CCNORM.rankOneExcitation` — the concrete single-excitation term
    `x ↦ ⟨Φ₀|x⟩ · v` with `v` an excited determinant;
  * `CCNORM.ClusterSystem` — a normalized reference determinant `Φ₀`, a cluster
    operator `T̂` whose moments `⟨Φ₀|T̂^k|Φ₀⟩` vanish for `k ≥ 1`, and the
    kernel `QuantityConvention` recording that the overlap is dimensionless;
  * `CCNORM.ClusterSystem.ccWavefunction` — the card's `Ψ_CC = e^{T̂} Φ₀`;
  * `CCNORM.ClusterSystem.referenceOverlap` — `⟨Φ₀|Ψ_CC⟩`, the reference
    coefficient fixed by intermediate normalization;
  * `CCNORM.ClusterSystem.selfOverlap` — `⟨Ψ_CC|Ψ_CC⟩`, which is in general
    different from `1`;
  * `CCNORM.WitnessSpace` and `CCNORM.witnessRef`, `CCNORM.witnessExcited1`,
    `CCNORM.witnessExcited2` — a concrete three-determinant model used for the
    non-vacuity and non-normalization checks.

  The state space is an arbitrary complete inner product space over `ℂ`; no
  finite-dimensionality, no choice of orbitals and no truncation of the
  excitation rank is baked into the definitions.

  理论卡 TH-000069 —— 耦合簇中间归一化，定义模块。

  理论卡固定如下对象：归一化参考行列式 `Φ₀` 为参考态，耦合簇波函数为
  `Ψ_CC = e^{T̂} Φ₀`，其中 `T̂ = T̂₁ + T̂₂ + ⋯` 的每一项至少产生一个激发。
  激发行列式与 `Φ₀` 正交，故对任意 `k ≥ 1` 有 `⟨Φ₀|T̂^k|Φ₀⟩ = 0`，从而
  `⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|Φ₀⟩ = 1`。通常 `⟨Ψ_CC|Ψ_CC⟩ ≠ 1`，因为激发行列式的范数
  不必为零。在相同的参考态与相位约定下，该结论对未截断与按激发级次截断的簇算符
  均成立。

  本模块给出模型数据：`CCNORM.excitedSpace`（激发行列式子空间，即 `Φ₀` 的正交补）、
  `CCNORM.IsExcitationOperator`（簇算符的升激发级次条件）、
  `CCNORM.rankOneExcitation`（具体单激发项 `x ↦ ⟨Φ₀|x⟩ · v`，`v` 为激发行列式）、
  `CCNORM.ClusterSystem`（归一化参考行列式 `Φ₀`、满足 `k ≥ 1` 时矩
  `⟨Φ₀|T̂^k|Φ₀⟩ = 0` 的簇算符 `T̂`，以及记录重叠无量纲的 kernel
  `QuantityConvention`）、`CCNORM.ClusterSystem.ccWavefunction`（卡片中的
  `Ψ_CC = e^{T̂} Φ₀`）、`CCNORM.ClusterSystem.referenceOverlap`
  （`⟨Φ₀|Ψ_CC⟩`，即被中间归一化固定的参考组态系数）、
  `CCNORM.ClusterSystem.selfOverlap`（`⟨Ψ_CC|Ψ_CC⟩`，通常不等于 1），以及
  `CCNORM.WitnessSpace` 与 `CCNORM.witnessRef`、`CCNORM.witnessExcited1`、
  `CCNORM.witnessExcited2`（用于非空性与非归一化检查的具体三行列式模型）。

  态空间取任意完备的复内积空间；定义中不固定有限维性、不选定轨道，也不固定激发
  级次截断。
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import ChemLean.Kernel.Units

namespace CCNORM

open scoped InnerProductSpace ComplexInnerProductSpace
open ChemLean.Kernel

section Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The excited-determinant subspace of a reference determinant `Φ₀`: the
orthogonal complement of `Φ₀`, which contains every excited determinant.

    激发行列式子空间：`Φ₀` 的正交补，包含全部激发行列式。 -/
def excitedSpace (ref : E) : Submodule ℂ E where
  carrier := {x : E | ⟪ref, x⟫ = 0}
  add_mem' {x y} hx hy := by
    change ⟪ref, x⟫ = 0 at hx
    change ⟪ref, y⟫ = 0 at hy
    change ⟪ref, x + y⟫ = 0
    rw [inner_add_right, hx, hy, add_zero]
  zero_mem' := by
    change ⟪ref, 0⟫ = 0
    simp
  smul_mem' c x hx := by
    change ⟪ref, x⟫ = 0 at hx
    change ⟪ref, c • x⟫ = 0
    rw [inner_smul_right, hx, mul_zero]

/-- Membership in the excited-determinant subspace is orthogonality to `Φ₀`.

    属于激发行列式子空间等价于与 `Φ₀` 正交。 -/
theorem mem_excitedSpace {ref x : E} : x ∈ excitedSpace ref ↔ ⟪ref, x⟫ = 0 := Iff.rfl

/-- A cluster term generates at least one excitation: it sends the reference
determinant into the excited-determinant subspace and leaves that subspace
invariant, so it never returns to the reference sector.

    簇算符项至少产生一个激发：它把参考行列式送入激发行列式子空间，并保持该子空间
    不变，因此不会回到参考组态。 -/
def IsExcitationOperator (ref : E) (T : E →L[ℂ] E) : Prop :=
  T ref ∈ excitedSpace ref ∧ ∀ x ∈ excitedSpace ref, T x ∈ excitedSpace ref

/-- The single-excitation cluster term `T̂ x = ⟨Φ₀|x⟩ · v` built from an excited
determinant `v`.

    由激发行列式 `v` 构成的单激发簇算符项 `T̂ x = ⟨Φ₀|x⟩ · v`。 -/
noncomputable def rankOneExcitation (ref v : E) : E →L[ℂ] E :=
  (innerSL ℂ ref).smulRight v

end Structure

/-- A coupled-cluster normalization setup: a normalized reference determinant
`Φ₀`, a cluster operator `T̂`, and the card's moment condition
`⟨Φ₀|T̂^k|Φ₀⟩ = 0` for every `k ≥ 1`.  The convention field reuses the kernel
`QuantityConvention` and records that the overlap is dimensionless and
referenced to the normalized reference determinant.

    耦合簇归一化设定：归一化参考行列式 `Φ₀`、簇算符 `T̂`，以及卡片条件
    `⟨Φ₀|T̂^k|Φ₀⟩ = 0`（任意 `k ≥ 1`）。约定字段复用 kernel 的
    `QuantityConvention`，记录重叠无量纲、以归一化参考行列式为参考态。 -/
structure ClusterSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- The reference determinant `Φ₀`.  参考行列式 `Φ₀`。 -/
  ref : E
  /-- `Φ₀` is normalized.  `Φ₀` 已归一化。 -/
  ref_norm : ‖ref‖ = 1
  /-- The cluster operator `T̂`.  簇算符 `T̂`。 -/
  cluster : E →L[ℂ] E
  /-- `⟨Φ₀|T̂^k|Φ₀⟩ = 0` for every `k ≥ 1`.  对任意 `k ≥ 1` 有 `⟨Φ₀|T̂^k|Φ₀⟩ = 0`。 -/
  moments_vanish : ∀ k : ℕ, 1 ≤ k → ⟪ref, (cluster ^ k) ref⟫ = 0
  /-- Units and reference-state convention of the overlap.  重叠的单位与参考态约定。 -/
  convention : QuantityConvention := {
    symbol := "⟨Φ₀|e^{T̂}|Φ₀⟩"
    unit := "1 (dimensionless)"
    reference := "normalized reference determinant Φ₀" }

namespace ClusterSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The coupled-cluster wavefunction `Ψ_CC = e^{T̂} Φ₀`.

    耦合簇波函数 `Ψ_CC = e^{T̂} Φ₀`。 -/
noncomputable def ccWavefunction (S : ClusterSystem E) : E := NormedSpace.exp S.cluster S.ref

/-- The reference coefficient `⟨Φ₀|Ψ_CC⟩` fixed by intermediate normalization.

    由中间归一化固定的参考组态系数 `⟨Φ₀|Ψ_CC⟩`。 -/
noncomputable def referenceOverlap (S : ClusterSystem E) : ℂ := ⟪S.ref, S.ccWavefunction⟫

/-- The full normalization integral `⟨Ψ_CC|Ψ_CC⟩`.

    完整归一化积分 `⟨Ψ_CC|Ψ_CC⟩`。 -/
noncomputable def selfOverlap (S : ClusterSystem E) : ℂ :=
  ⟪S.ccWavefunction, S.ccWavefunction⟫

end ClusterSystem

/-- Concrete three-determinant model used for the non-vacuity and
non-normalization checks.

    用于非空性与非归一化检查的具体三行列式模型。 -/
abbrev WitnessSpace : Type := EuclideanSpace ℂ (Fin 3)

/-- The reference determinant `Φ₀` of the witness model.

    见证模型的参考行列式 `Φ₀`。 -/
noncomputable def witnessRef : WitnessSpace := EuclideanSpace.single 0 1

/-- The first excited determinant of the witness model.

    见证模型的第一个激发行列式。 -/
noncomputable def witnessExcited1 : WitnessSpace := EuclideanSpace.single 1 1

/-- The second excited determinant of the witness model.

    见证模型的第二个激发行列式。 -/
noncomputable def witnessExcited2 : WitnessSpace := EuclideanSpace.single 2 1

end CCNORM
