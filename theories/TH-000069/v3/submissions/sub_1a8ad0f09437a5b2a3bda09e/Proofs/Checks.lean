/-
  Theory TH-000069 — Coupled-Cluster Intermediate Normalization
  Concrete witness checks.

  Instantiates the abstract results of `Proofs/Core.lean` on the explicit
  three-determinant model `CCNORM.WitnessSpace = EuclideanSpace ℂ (Fin 3)` with
  reference determinant `Φ₀ = e₀` and excited determinants `e₁`, `e₂`.  The
  checks show that the hypotheses are satisfiable, that the reference
  coefficient is one in both the single-term and the excitation-truncated
  case, and that the full normalization integral is `2 ≠ 1`.

  理论卡 TH-000069 —— 耦合簇中间归一化，具体见证检查。

  在显式三行列式模型 `CCNORM.WitnessSpace = EuclideanSpace ℂ (Fin 3)`（参考行列式
  `Φ₀ = e₀`，激发行列式 `e₁`、`e₂`）上实例化 `Proofs/Core.lean` 的抽象结果。
  这些检查表明假设可满足、单项与按激发级次截断两种情形下参考系数均为 1，并且完整
  归一化积分等于 `2 ≠ 1`。
-/
import Definitions
import Proofs.Core

namespace CCNORM

open scoped InnerProductSpace ComplexInnerProductSpace

/-! ### The witness model -/

/-- The reference determinant of the witness model is normalized.

    见证模型的参考行列式已归一化。 -/
theorem witnessRef_norm : ‖witnessRef‖ = 1 := by
  simp [witnessRef]

/-- The first excited determinant of the witness model is nonzero, so its norm
does not vanish.

    见证模型的第一个激发行列式非零，因此其范数不为零。 -/
theorem witnessExcited1_ne_zero : witnessExcited1 ≠ 0 := by
  intro h
  have h1 := congr_arg (fun x : WitnessSpace => x 1) h
  simp [witnessExcited1] at h1

/-- The first excited determinant is orthogonal to the reference determinant.

    第一个激发行列式与参考行列式正交。 -/
theorem witness_orthogonal1 : ⟪witnessRef, witnessExcited1⟫ = 0 := by
  simp [witnessRef, witnessExcited1, EuclideanSpace.inner_single_left]

/-- The second excited determinant is orthogonal to the reference determinant.

    第二个激发行列式与参考行列式正交。 -/
theorem witness_orthogonal2 : ⟪witnessRef, witnessExcited2⟫ = 0 := by
  simp [witnessRef, witnessExcited2, EuclideanSpace.inner_single_left]

/-- The witness coupled-cluster setup with the single-excitation cluster
operator `T̂ x = ⟨Φ₀|x⟩ · e₁`.

    取单激发簇算符 `T̂ x = ⟨Φ₀|x⟩ · e₁` 的见证耦合簇设定。 -/
noncomputable def witnessSystem : ClusterSystem WitnessSpace :=
  ClusterSystem.ofExcitationOperator witnessRef witnessRef_norm
    (rankOneExcitation witnessRef witnessExcited1) (isExcitationOperator_rankOne witness_orthogonal1)

/-- The two cluster terms of the excitation-truncated witness setup.

    按激发级次截断的见证设定的两个簇算符项。 -/
noncomputable def witnessClusterTerm (i : Fin 2) : WitnessSpace →L[ℂ] WitnessSpace :=
  rankOneExcitation witnessRef (if i = 0 then witnessExcited1 else witnessExcited2)

theorem witnessClusterTerm_excitation (i : Fin 2) :
    IsExcitationOperator witnessRef (witnessClusterTerm i) := by
  refine isExcitationOperator_rankOne ?_
  by_cases hi : i = 0
  · simp [hi, witness_orthogonal1]
  · simp [hi, witness_orthogonal2]

/-- The witness coupled-cluster setup with the excitation-truncated cluster
operator `T̂ = T̂₁ + T̂₂`.

    取按激发级次截断的簇算符 `T̂ = T̂₁ + T̂₂` 的见证耦合簇设定。 -/
noncomputable def witnessTruncatedSystem : ClusterSystem WitnessSpace :=
  ClusterSystem.ofExcitationSum witnessRef witnessRef_norm Finset.univ witnessClusterTerm
    (fun i _ => witnessClusterTerm_excitation i)

/-! ### Checks -/

/-- Non-vacuity of the primary theorem: the concrete witness system satisfies
the hypotheses and has reference coefficient one.

    主定理的非空性：具体见证系统满足假设，且参考系数为 1。 -/
theorem witness_referenceOverlap : witnessSystem.referenceOverlap = 1 :=
  witnessSystem.referenceOverlap_eq_one

/-- The witness wavefunction is `Ψ_CC = Φ₀ + e₁`, so `⟨Ψ_CC|Ψ_CC⟩ = 2`.

    见证波函数为 `Ψ_CC = Φ₀ + e₁`，因此 `⟨Ψ_CC|Ψ_CC⟩ = 2`。 -/
theorem witness_selfOverlap : witnessSystem.selfOverlap = 2 := by
  unfold witnessSystem
  rw [selfOverlap_rankOne_eq witnessRef witnessExcited1 witnessRef_norm witness_orthogonal1]
  have hv : ‖witnessExcited1‖ = 1 := by simp [witnessExcited1]
  rw [hv]
  norm_num

/-- The witness system shows that the coupled-cluster wavefunction need not be
normalized: `⟨Ψ_CC|Ψ_CC⟩ = 2 ≠ 1`.

    见证系统表明耦合簇波函数不必归一化：`⟨Ψ_CC|Ψ_CC⟩ = 2 ≠ 1`。 -/
theorem witness_selfOverlap_ne_one : witnessSystem.selfOverlap ≠ 1 := by
  rw [witness_selfOverlap]
  norm_num

/-- The squared norm of the witness wavefunction is `2`.

    见证波函数的平方范数为 `2`。 -/
theorem witness_norm_sq : ‖witnessSystem.ccWavefunction‖ ^ 2 = 2 := by
  have h := witness_selfOverlap
  unfold ClusterSystem.selfOverlap at h
  rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h

/-- The truncated witness setup really uses the two-term cluster operator
`T̂ = T̂₁ + T̂₂`.

    截断见证设定确实使用两项簇算符 `T̂ = T̂₁ + T̂₂`。 -/
theorem witnessTruncated_cluster :
    witnessTruncatedSystem.cluster = witnessClusterTerm 0 + witnessClusterTerm 1 := by
  change (∑ i : Fin 2, witnessClusterTerm i) = witnessClusterTerm 0 + witnessClusterTerm 1
  rw [Fin.sum_univ_two]

/-- The excitation-truncated witness system also has reference coefficient one.

    按激发级次截断的见证系统的参考系数同样为 1。 -/
theorem witnessTruncated_referenceOverlap : witnessTruncatedSystem.referenceOverlap = 1 :=
  witnessTruncatedSystem.referenceOverlap_eq_one

/-- The phase convention on the witness system: a global rephasing by `i` leaves
the reference coefficient equal to one.

    见证系统上的相位约定：乘以 `i` 的整体相位变换后参考系数仍为 1。 -/
theorem witness_phase_overlap :
    ⟪Complex.I • witnessSystem.ref,
      NormedSpace.exp witnessSystem.cluster (Complex.I • witnessSystem.ref)⟫ = 1 :=
  referenceOverlap_phase witnessSystem Complex.I (by simp)

end CCNORM
