/-
  ChemLean.CASSCF — non-vacuity and concrete checks
  Proof layer: witness models and states.

  【中文】本文件提供非空性/非平凡性见证：完整 CI 模型 `idModel` 是非空实例；二轨道交换酉
  作用把第一基组态送到第二基组态，因此作用不是恒等；恒等 Hamilton 量下的能量为 1，且主定理
  在态发生改变时仍给出相等的能量。
  [English] This file provides non-vacuity/nontriviality witnesses: the full-CI model `idModel`
  is a nonempty instance; the two-orbital swap unitary sends the first basis configuration to the
  second, so the action is not the identity; the energy for the identity Hamiltonian is 1, and the
  primary theorem still gives equal energies while the state changes.
-/
import Definitions
import Proofs.UnitaryAction
import Proofs.Truncation

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】二轨道完整 CI 模型的具体实例（表示同态取恒等）。
[English] A concrete two-orbital full-CI model instance (the representation is the identity). -/
def exampleModel : FullCIModel 2 2 :=
  FullCIModel.idModel 2

/-- 【中文】第一基组态 `e₀`。
[English] The first basis configuration `e₀`. -/
def examplePsi : CIState 2 :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- 【中文】交换作用不是恒等：`e₀` 被送到 `e₁ ≠ e₀`。
[English] The swap action is not the identity: `e₀` is sent to `e₁ ≠ e₀`. -/
theorem swap_action_nontrivial :
    ciAction 2 swapUnitary examplePsi ≠ examplePsi := by
  rw [examplePsi, swap_action_single]
  intro h
  have h1 := congrArg (fun x : CIState 2 => x.ofLp 0) h
  simp at h1

/-- 【中文】模型实例非空且作用非平凡。
[English] The model instance is nonempty and the action is nontrivial. -/
theorem exampleModel_nontrivial :
    (exampleModel.act swapUnitary) ≠ (LinearIsometryEquiv.refl ℂ (CIState 2)) := by
  intro h
  have h1 : exampleModel.act swapUnitary examplePsi = examplePsi := by
    rw [h]
    rfl
  exact swap_action_nontrivial h1

/-- 【中文】恒等 Hamilton 量是自伴的，因此主定理的自伴性假设可满足。
[English] The identity Hamiltonian is self-adjoint, so the self-adjointness hypothesis of the
primary theorem is satisfiable. -/
theorem identity_isSelfAdjoint :
    IsSelfAdjoint (ContinuousLinearMap.id ℂ (CIState 2)) := by
  change star (ContinuousLinearMap.id ℂ (CIState 2)) = ContinuousLinearMap.id ℂ (CIState 2)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]

/-- 【中文】恒等 Hamilton 量下，第一基组态的能量为 `1`。
[English] Under the identity Hamiltonian, the energy of the first basis configuration is `1`. -/
theorem example_energy_value :
    rayleighEnergy (ContinuousLinearMap.id ℂ (CIState 2)) examplePsi = 1 := by
  simp [rayleighEnergy, expectation, examplePsi]

/-- 【中文】主定理在具体实例中的结论：交换作用改变了态，但恒等（协变）Hamilton 量下的能量
仍相等。由于 `swap_action_nontrivial` 已证明态确实改变，这个等式不是定义展开的 `rfl`。
[English] The primary theorem's conclusion in a concrete instance: the swap action changes the
state, yet the energy under the identity (covariant) Hamiltonian remains equal. Since
`swap_action_nontrivial` proves the state really changes, this equality is not a definitional
`rfl`. -/
theorem example_energy_invariance :
    rayleighEnergy (exampleModel.covariant swapUnitary
        (ContinuousLinearMap.id ℂ (CIState 2)))
        (exampleModel.act swapUnitary examplePsi) =
      rayleighEnergy (ContinuousLinearMap.id ℂ (CIState 2)) examplePsi :=
  energy_invariant_of_model exampleModel swapUnitary _ examplePsi

/-- 【中文】协变恒等 Hamilton 量仍是恒等，因此上述例子的能量可直接算为 `1`。
[English] The covariant identity Hamiltonian is still the identity, so the energy in the above
example can be computed directly as `1`. -/
theorem example_energy_invariance_value :
    rayleighEnergy (exampleModel.covariant swapUnitary
        (ContinuousLinearMap.id ℂ (CIState 2)))
        (exampleModel.act swapUnitary examplePsi) = 1 := by
  rw [example_energy_invariance]
  exact example_energy_value

end

end ChemLean.CASSCF
