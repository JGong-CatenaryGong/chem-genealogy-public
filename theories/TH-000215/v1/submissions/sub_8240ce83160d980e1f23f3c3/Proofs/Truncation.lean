/-
  ChemLean.CASSCF — full configuration space versus truncated CI
  Proof layer: the completeness hypothesis is not removable.

  【中文】本文件给出截断 CI 的反例：只含一个组态的一维子空间在活性轨道交换下不被保持，
  旋转后的态离开该子空间。因此"完整组态空间"假设不能替换为任意截断 CI 展开；这与卡片
  明确声明的适用范围一致。
  [English] This file gives a truncated-CI counterexample: the one-dimensional subspace spanned
  by a single configuration is not preserved by an active-orbital swap, and the rotated state
  leaves that subspace. Hence the "full configuration space" hypothesis cannot be replaced by an
  arbitrary truncated CI expansion, in agreement with the card's explicit scope restriction.
-/
import Definitions
import Proofs.UnitaryAction

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】交换酉作用把第一个基组态送到第二个基组态。
[English] The swap unitary action sends the first basis configuration to the second. -/
theorem swap_action_single :
    ciAction 2 swapUnitary (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [ciAction_apply]
  ext i
  fin_cases i <;>
    simp [swapUnitary, swapMatrix, Matrix.mulVec, dotProduct]

/-- 【中文】第二个基组态不属于只含第一个基组态的截断子空间。
[English] The second basis configuration does not belong to the truncated subspace spanned by
the first basis configuration. -/
theorem single_one_not_mem_singleConfigSubspace :
    EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∉ singleConfigSubspace := by
  intro h
  rw [singleConfigSubspace, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h1 := congrArg (fun x : CIState 2 => x.ofLp 1) hc
  simp at h1

/-- 【中文】截断子空间是真正的子空间，不等于完整组态空间。
[English] The truncated subspace is a proper subspace, not the full configuration space. -/
theorem singleConfigSubspace_ne_top : singleConfigSubspace ≠ ⊤ := by
  intro h
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ singleConfigSubspace := by
    rw [h]
    exact Submodule.mem_top
  exact single_one_not_mem_singleConfigSubspace hmem

/-- 【中文】截断 CI 不被活性酉作用保持：存在一个活性酉变换与一个属于该截断子空间的态，
其旋转后离开该子空间。这直接说明完整组态空间假设不可省略。
[English] Truncated CI is not preserved by active unitary actions: there exist an active unitary
and a state in the truncated subspace whose rotated image leaves the subspace. This directly
shows that the full-configuration-space hypothesis cannot be omitted. -/
theorem truncatedCI_not_invariant :
    ∃ (U : ActiveUnitary 2) (Ψ : CIState 2),
      Ψ ∈ singleConfigSubspace ∧ ciAction 2 U Ψ ∉ singleConfigSubspace := by
  refine ⟨swapUnitary, EuclideanSpace.single (0 : Fin 2) (1 : ℂ), ?_, ?_⟩
  · exact Submodule.subset_span (Set.mem_singleton _)
  · rw [swap_action_single]
    exact single_one_not_mem_singleConfigSubspace

end

end ChemLean.CASSCF
