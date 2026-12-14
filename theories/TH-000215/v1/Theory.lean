/-
  ChemLean.CASSCF — CASSCF Active-Space Unitary Invariance
  Theory card TH-000215, version 1. Root module of the formalization artifact.

  【中文】本工件形式化理论卡 TH-000215（CASSCF 活性空间酉不变性）。

  **理论陈述**：对 CASSCF$(n,m)$ 波函数，活性空间 $\mathcal A$ 由 $m$ 个正交归一活性轨道
  张成，组态空间包含 $\mathcal A$ 中 $n$ 个活性电子在指定自旋与空间对称性下的全部行列式或
  自旋匹配组态态函数。令 $U$ 为仅作用于 $\mathcal A$ 的任意酉变换，非活性/外部轨道与全部
  Hamilton 矩阵元作协变变换。由于全部允许组态均已包含，活性组态空间在 $U$ 下不变，变分
  CASSCF 能量 $E=\langle\Psi|\hat H|\Psi\rangle/\langle\Psi|\Psi\rangle$ 与收敛波函数
  作为 Hilbert 空间中的态均不变。活性自然轨道可选取为使活性 1-RDM 对角化，但其本征值是
  占据数，而不是唯一定义的活性轨道能量。

  **形式化模型**（详见 `Definitions.lean`）：
  * `ActiveOrbital m` / `CIState d`：有限维复 Hilbert 空间；
  * `FullCIModel m d`：活性轨道酉群到组态空间酉群的幺半群同态 `rep`，编码"完整组态空间
    包含全部组态，任意活性酉旋转诱导组态空间酉变换"；
  * `FullCIModel.act U`：诱导的组态空间酉作用；
  * `FullCIModel.covariant U H = act U · H · (act U)⁻¹`：协变 Hamilton 量；
  * `rayleighEnergy H Ψ`：Rayleigh 商能量；
  * `oneRDMConj U Γ = U Γ U†` 与 `occupationSpectrum Γ`：活性 1-RDM 的变换与占据数谱。

  **主定理**（`ChemLean.CASSCF.casscf_activeUnitary_invariance`）：
  对任意完整 CI 模型 `M`、任意活性酉变换 `U`、任意 Hamilton 量 `H` 与任意态 `Ψ`，
  1. `E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`；
  2. 对任意可观测量 `A`，协变期望值不变；
  3. 范数不变；
  4. `M.act U` 是双射。
  因而完整组态空间在活性酉作用下稳定，能量与 Hilbert 空间态不变。

  **其它结果**：
  * `naturalOccupation_spectrum_invariance`：占据数谱在 `Γ ↦ U Γ U†` 下不变；
  * `activeOrbitalEnergy_readout_not_unique`：逐轨道对角读出不是酉不变量（`diag(2,0)` 的
    交换反例）；
  * `truncatedCI_breaks_invariance`：单组态截断 CI 不被活性酉作用保持，故完整组态空间
    假设不可省；
  * `fullCI_action_bijective_isometry`：完整组态空间上的活性酉作用是双射等距；
  * `casscf_energy_invariance`：主定理的能量分量。

  **未声称 / 范围限制**（详见 `report.json`）：本工件不推导二次量子化意义下的组态空间
  表示（`FullCIModel.rep` 是显式模型字段）；不形式化具体有效 Fock 算子的非唯一性，只形式化
  占据数谱不变与逐轨道读出依赖基这两条可机械检查的断言；不自旋/空间对称性标签的具体构造；
  不涉及活性-非活性或活性-外部旋转；不把 Koopmans 冻结轨道定理用于 CASSCF 活性轨道。
  无 `sorry`、`admit`、自定义 `axiom`、`native_decide` 或 `unsafe`；未全量 `import Mathlib`。

  [English] This artifact formalizes theory card TH-000215 (CASSCF active-space unitary
  invariance).

  **Theory statement**: For a CASSCF$(n,m)$ wavefunction, the active space $\mathcal A$ is
  spanned by $m$ orthonormal active orbitals, and the configuration space contains every
  determinant or spin-adapted configuration state function of $n$ active electrons in
  $\mathcal A$ with the chosen spin and space symmetry. Let $U$ be any unitary transformation
  acting only on $\mathcal A$, with inactive/external orbitals and all Hamiltonian matrix elements
  transformed covariantly. Because every allowed configuration is already included, the active
  configuration space is unchanged by $U$, and the variational CASSCF energy
  $E=\langle\Psi|\hat H|\Psi\rangle/\langle\Psi|\Psi\rangle$ and the converged wavefunction as an
  element of Hilbert space are unchanged. Active natural orbitals may be chosen to diagonalize the
  active 1-RDM, but their eigenvalues are occupation numbers, not uniquely defined active orbital
  energies.

  **Formal model** (see `Definitions.lean`):
  * `ActiveOrbital m` / `CIState d`: finite-dimensional complex Hilbert spaces;
  * `FullCIModel m d`: a monoid homomorphism `rep` from the active-orbital unitary group to the
    unitary group of the configuration space, encoding that the full configuration space contains
    every configuration and every active unitary rotation induces a unitary transformation of the
    configuration space;
  * `FullCIModel.act U`: the induced unitary action on the configuration space;
  * `FullCIModel.covariant U H = act U · H · (act U)⁻¹`: the covariant Hamiltonian;
  * `rayleighEnergy H Ψ`: the Rayleigh-quotient energy;
  * `oneRDMConj U Γ = U Γ U†` and `occupationSpectrum Γ`: the active 1-RDM transformation and its
    occupation-number spectrum.

  **Primary theorem** (`ChemLean.CASSCF.casscf_activeUnitary_invariance`): for every full-CI
  model `M`, every active unitary `U`, every Hamiltonian `H` and every state `Ψ`,
  1. `E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`;
  2. for every observable `A`, the covariant expectation value is invariant;
  3. the norm is invariant;
  4. `M.act U` is a bijection.
  Hence the full configuration space is stable under active unitary actions, and the energy and
  the Hilbert-space state are unchanged.

  **Other results**:
  * `naturalOccupation_spectrum_invariance`: the occupation-number spectrum is invariant under
    `Γ ↦ U Γ U†`;
  * `activeOrbitalEnergy_readout_not_unique`: the per-orbital diagonal readout is not a unitary
    invariant (the swap counterexample on `diag(2,0)`);
  * `truncatedCI_breaks_invariance`: a single-configuration truncated CI space is not preserved
    by active unitary actions, so the full-configuration-space hypothesis cannot be dropped;
  * `fullCI_action_bijective_isometry`: the active unitary action on the full configuration space
    is a bijective isometry;
  * `casscf_energy_invariance`: the energy component of the primary theorem.

  **Non-claims / scope limitations** (see `report.json`): this artifact does not derive the
  second-quantized configuration-space representation (`FullCIModel.rep` is an explicit model
  field); it does not formalize the non-uniqueness of a specific effective Fock operator, only the
  two machine-checkable assertions that the occupation-number spectrum is invariant and that
  per-orbital readouts are basis-dependent; it does not construct spin/spatial symmetry labels
  concretely; it does not treat active–inactive or active–external rotations; and it does not
  apply Koopmans' frozen-orbital theorem to CASSCF active orbitals. There is no `sorry`, `admit`,
  custom `axiom`, `native_decide` or `unsafe`; there is no full `import Mathlib`.
-/
import Statements

namespace ChemLean.CASSCF

end ChemLean.CASSCF
