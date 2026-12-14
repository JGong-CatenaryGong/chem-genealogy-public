/-
  ChemLean.CASSCF — CASSCF Active-Space Unitary Invariance
  Statement layer: the primary theorem and its main corollaries.

  【中文】本模块把理论卡 TH-000215 的陈述组装成主定理
  `casscf_activeUnitary_invariance`。设 `M` 是一个完整 CI 模型（活性轨道酉群到组态空间
  酉群的幺半群同态），`U` 是任意活性轨道酉变换，`H` 是组态空间上的（连续线性）Hamilton
  量，`Ψ` 是组态空间中的波函数。令 `M.act U` 为诱导的组态空间酉作用，`M.covariant U H`
  为协变 Hamilton 量 `M.act U · H · (M.act U)⁻¹`。主定理断言：
  1. 变分 CASSCF 能量不变：`E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`；
  2. 更强的逐可观测量形式：对任意可观测量 `A`，
     `⟪M.act U Ψ, (M.covariant U A)(M.act U Ψ)⟫ = ⟪Ψ, A Ψ⟫`；
  3. 态的范数不变：`⟪M.act U Ψ, M.act U Ψ⟫ = ⟪Ψ, Ψ⟫`；
  4. `M.act U` 是组态空间上的双射，因此完整组态空间在该作用下稳定；
  5. 协变 Hamilton 量 `M.covariant U H` 仍自伴。

  另外给出：
  * `casscf_energy_invariance`：主定理的能量分量；
  * `naturalOccupation_spectrum_invariance`：活性 1-RDM 的占据数谱在 `Γ ↦ U Γ U†` 下不变；
  * `activeOrbitalEnergy_readout_not_unique`：逐轨道对角读出不是酉不变量（具体反例）；
  * `truncatedCI_breaks_invariance`：单组态截断 CI 不被活性酉作用保持，故完整组态空间
    假设不可省；
  * `fullCI_action_bijective_isometry`：完整组态空间上的酉作用是双射等距。

  [English] This module assembles the statement of theory card TH-000215 into the primary
  theorem `casscf_activeUnitary_invariance`. Let `M` be a full-CI model (a monoid homomorphism
  from the active-orbital unitary group to the unitary group of the configuration space), `U` an
  arbitrary active-orbital unitary, `H` a (continuous linear) Hamiltonian on the configuration
  space, and `Ψ` a wavefunction in the configuration space. Let `M.act U` be the induced unitary
  action on the configuration space and `M.covariant U H` the covariant Hamiltonian
  `M.act U · H · (M.act U)⁻¹`. The primary theorem asserts:
  1. the variational CASSCF energy is invariant: `E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`;
  2. the stronger per-observable form: for every observable `A`,
     `⟪M.act U Ψ, (M.covariant U A)(M.act U Ψ)⟫ = ⟪Ψ, A Ψ⟫`;
  3. the state norm is invariant: `⟪M.act U Ψ, M.act U Ψ⟫ = ⟪Ψ, Ψ⟫`;
  4. `M.act U` is a bijection of the configuration space, so the full configuration space is
     stable under the action;
  5. the covariant Hamiltonian `M.covariant U H` remains self-adjoint.

  The module also provides:
  * `casscf_energy_invariance`: the energy component of the primary theorem;
  * `naturalOccupation_spectrum_invariance`: the occupation-number spectrum of the active 1-RDM
    is invariant under `Γ ↦ U Γ U†`;
  * `activeOrbitalEnergy_readout_not_unique`: the per-orbital diagonal readout is not a unitary
    invariant (a concrete counterexample);
  * `truncatedCI_breaks_invariance`: a single-configuration truncated CI space is not preserved
    by active unitary actions, so the full-configuration-space hypothesis cannot be dropped;
  * `fullCI_action_bijective_isometry`: the unitary action on the full configuration space is a
    bijective isometry.
-/
import Proofs
import Proofs.Checks
import Proofs.OneRDM
import Proofs.Truncation
import Proofs.UnitaryAction

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】**主定理（CASSCF 活性空间酉不变性）**。设 `M` 是完整 CI 模型，`U` 是活性轨道
酉变换，`H` 是协变变换下的 Hamilton 量，`Ψ` 是组态空间中的波函数。则
1. 变分 CASSCF 能量不变；
2. 对任意可观测量 `A`，协变期望值不变；
3. 波函数范数不变；
4. 诱导的组态空间作用是双射；
5. 协变 Hamilton 量仍自伴。

这些结论共同形式化"完整组态空间包含全部组态，故活性轨道酉旋转只改变轨道表示、不改变
Hilbert 空间中的态与能量"这一核心断言。

[English] **Primary theorem (CASSCF active-space unitary invariance).** Let `M` be a full-CI
model, `U` an active-orbital unitary, `H` a Hamiltonian under covariant transformation, and `Ψ` a
wavefunction in the configuration space. Then
1. the variational CASSCF energy is invariant;
2. for every observable `A`, the covariant expectation value is invariant;
3. the wavefunction norm is invariant;
4. the induced action on the configuration space is a bijection;
5. the covariant Hamiltonian remains self-adjoint.

Together these formalize the core assertion that "the full configuration space contains every
configuration, so an active-orbital unitary rotation changes only the orbital representation, not
the Hilbert-space state or the energy". -/
theorem casscf_activeUnitary_invariance {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (H : CIOperator d) (hH : IsSelfAdjoint H) (Ψ : CIState d) :
    (rayleighEnergy (M.covariant U H) (M.act U Ψ) = rayleighEnergy H Ψ) ∧
    (∀ A : CIOperator d, expectation (M.covariant U A) (M.act U Ψ) = expectation A Ψ) ∧
    (inner ℂ (M.act U Ψ) (M.act U Ψ) = inner ℂ Ψ Ψ) ∧
    Function.Bijective (M.act U) ∧
    IsSelfAdjoint (M.covariant U H) := by
  refine ⟨energy_invariant_of_model M U H Ψ, ?_, ?_, ?_, ?_⟩
  · intro A
    exact observable_equivariance M U A Ψ
  · exact (M.act U).inner_map_map Ψ Ψ
  · exact (M.act U).bijective
  · exact covariant_isSelfAdjoint (M.act U) hH

/-- 【中文】主定理的能量分量：在完整 CI 模型下，任意活性轨道酉变换与协变 Hamilton 量使
变分 CASSCF 能量不变。
[English] The energy component of the primary theorem: under a full-CI model, every
active-orbital unitary together with the covariant Hamiltonian leaves the variational CASSCF
energy invariant. -/
theorem casscf_energy_invariance {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (H : CIOperator d) (_hH : IsSelfAdjoint H) (Ψ : CIState d) :
    rayleighEnergy (M.covariant U H) (M.act U Ψ) = rayleighEnergy H Ψ :=
  energy_invariant_of_model M U H Ψ

/-- 【中文】完整组态空间上的活性酉作用是双射等距。
[English] The active unitary action on the full configuration space is a bijective isometry. -/
theorem fullCI_action_bijective_isometry (d : ℕ) (U : ActiveUnitary d) :
    Function.Bijective (ciAction d U) ∧
      (∀ Ψ Φ : CIState d, inner ℂ (ciAction d U Ψ) (ciAction d U Φ) = inner ℂ Ψ Φ) :=
  ⟨ciAction_bijective d U, fun Ψ Φ => ciAction_inner d U Ψ Φ⟩

/-- 【中文】活性 1-RDM 的占据数谱在活性轨道酉变换 `Γ ↦ U Γ U†` 下不变。自然轨道本征值
（占据数）是良定义的酉不变量。
[English] The occupation-number spectrum of the active 1-RDM is invariant under the
active-orbital unitary transformation `Γ ↦ U Γ U†`. Natural-orbital eigenvalues (occupation
numbers) are well-defined unitary invariants. -/
theorem naturalOccupation_spectrum_invariance {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    occupationSpectrum (oneRDMConj U Γ) = occupationSpectrum Γ :=
  occupationSpectrum_invariant U Γ

/-- 【中文】逐轨道对角读出不是酉不变量：对 `diag(2,0)` 作二轨道交换后，`(0,0)` 对角元由
`2` 变为 `0`。因此不能把某一轨道基下的对角元当作与基无关的"活性轨道能量"。
[English] The per-orbital diagonal readout is not a unitary invariant: after swapping the two
orbitals of `diag(2,0)`, the `(0,0)` diagonal entry changes from `2` to `0`. Hence a diagonal
entry in a chosen orbital basis cannot be treated as a basis-independent "active orbital energy".
-/
theorem activeOrbitalEnergy_readout_not_unique :
    (oneRDMConj swapUnitary exampleRDM) (0 : Fin 2) (0 : Fin 2) ≠
      exampleRDM (0 : Fin 2) (0 : Fin 2) :=
  diagonalReadout_not_invariant

/-- 【中文】单组态截断 CI 不被活性酉作用保持：存在一个活性酉变换与一个属于该截断子空间的
态，其旋转后离开该子空间。因此主定理要求的"完整组态空间"假设不可省略。
[English] A single-configuration truncated CI space is not preserved by active unitary actions:
there exist an active unitary and a state in the truncated subspace whose rotated image leaves the
subspace. Hence the "full configuration space" hypothesis of the primary theorem cannot be
omitted. -/
theorem truncatedCI_breaks_invariance :
    ∃ (U : ActiveUnitary 2) (Ψ : CIState 2),
      Ψ ∈ singleConfigSubspace ∧ ciAction 2 U Ψ ∉ singleConfigSubspace :=
  truncatedCI_not_invariant

end

end ChemLean.CASSCF
