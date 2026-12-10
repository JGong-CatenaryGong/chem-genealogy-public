import Proofs.LeftInterface
import Proofs.RightInterface

/-!
  Relation TH-000053 (Hartree–Fock SCF) ⟷ TH-000055 (Hückel MO) — Definitions module.

  【中文】本模块定义关系两侧的桥接对象：
  * `ChemRelation.hückelOperator`：三碳链的单电子 Hückel 算符 `H = chain3 P`，作为 AO 系数空间
    `Fin 3 → ℝ` 上的实线性自同态（矩阵-向量乘法）；
  * `ChemRelation.orbital`：参考占据轨道 `ψ_+`；
  * `ChemRelation.hückelHF`：零平均场（单电子）极限下的 Hartree–Fock 模型，`ĥ` 取 Hückel 算符，
    库仑/交换算符 `Ĵ = K̂ = 0`；
  * `ChemRelation.meanFieldHF`：带非零平均场 `L = Ĵ − K̂` 的对照 Hartree–Fock 模型；
  * 三个桥前提结构：`HückelSymbolBridge`（α/β 与 `ĥ` 矩阵元的符号映射）、`ZeroMeanFieldBridge`
    （Hückel 单电子近似下平均场为零）、`OccupiedOrbitalBridge`（`ψ_+` 是占据 Fock 本征轨道）。

  [English] This module defines the bridging objects of the relation:
  * `ChemRelation.hückelOperator`: the one-electron Hückel operator `H = chain3 P` of the three-carbon
    chain as a real linear endomorphism of the AO coefficient space `Fin 3 → ℝ` (matrix–vector product);
  * `ChemRelation.orbital`: the reference occupied orbital `ψ_+`;
  * `ChemRelation.hückelHF`: the Hartree–Fock model in the zero-mean-field (one-electron) limit, with
    `ĥ` the Hückel operator and `Ĵ = K̂ = 0`;
  * `ChemRelation.meanFieldHF`: a control Hartree–Fock model with a nonzero mean field `L = Ĵ − K̂`;
  * three bridge-premise structures: `HückelSymbolBridge` (symbol mapping α/β ↔ matrix elements of
    `ĥ`), `ZeroMeanFieldBridge` (the mean field vanishes in the Hückel one-electron approximation) and
    `OccupiedOrbitalBridge` (`ψ_+` is an occupied Fock eigen-orbital).
-/

namespace ChemRelation

/-- 【中文】三碳链的单电子 Hückel 算符，作为 AO 系数空间 `Fin 3 → ℝ` 上的实线性自同态；它就是
Hückel 哈密顿矩阵 `HMO.chain3 P` 的矩阵-向量乘法。

[English] The one-electron Hückel operator of the three-carbon chain as a real linear endomorphism of
the AO coefficient space `Fin 3 → ℝ`; it is the matrix–vector product of the Hückel Hamiltonian
matrix `HMO.chain3 P`. -/
noncomputable def hückelOperator (P : HMO.HückelParameters) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (HMO.chain3 P).mulVecLin

/-- 【中文】参考占据轨道：三碳链的成键 LCAO 系数向量 `ψ_+`。

[English] The reference occupied orbital: the bonding LCAO coefficient vector `ψ_+` of the
three-carbon chain. -/
noncomputable def orbital : Fin 1 → (Fin 3 → ℝ) := fun _ => HMO.psiPlus

/-- 【中文】零平均场（单电子）极限下的 Hartree–Fock 模型：单电子部分 `ĥ` 取 Hückel 算符，库仑与
交换算符取零，占据集为单元素集，占据轨道为 `ψ_+`。

[English] The Hartree–Fock model in the zero-mean-field (one-electron) limit: the one-electron part
`ĥ` is the Hückel operator, the Coulomb and exchange operators vanish, the occupied set is a
singleton and the occupied orbital is `ψ_+`. -/
noncomputable def hückelHF (P : HMO.HückelParameters) : HFSCF.HFModel (Fin 3 → ℝ) (Fin 1) where
  h := hückelOperator P
  J := fun _ => 0
  K := fun _ => 0
  occ := Finset.univ
  orbital := orbital
  detEnergy := fun _ => 0

/-- 【中文】带非零平均场 `L = Ĵ − K̂` 的对照 Hartree–Fock 模型，用于证明两种理论的可区分性。

[English] A control Hartree–Fock model with a nonzero mean field `L = Ĵ − K̂`, used to prove that the
two theories are distinguishable. -/
noncomputable def meanFieldHF (P : HMO.HückelParameters)
    (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) : HFSCF.HFModel (Fin 3 → ℝ) (Fin 1) where
  h := hückelOperator P
  J := fun _ => L
  K := fun _ => 0
  occ := Finset.univ
  orbital := orbital
  detEnergy := fun _ => 0

/-- 【中文】桥前提 B1（符号映射）：Hückel 参数 `α` 与 `β` 就是 HF 单电子算符 `ĥ` 的矩阵对角元与
成键对非对角元，即 `H_{ii} = α`、`H_{ij} = β A_{ij}`。

[English] Bridge premise B1 (symbol mapping): the Hückel parameters `α` and `β` are the diagonal and
bonded off-diagonal matrix elements of the HF one-electron operator `ĥ`, i.e. `H_{ii} = α` and
`H_{ij} = β A_{ij}`. -/
structure HückelSymbolBridge (P : HMO.HückelParameters) : Prop where
  /-- 对角元等于库仑积分 α / diagonal entries equal the Coulomb integral α -/
  diag_eq : ∀ i : Fin 3, HMO.chain3 P i i = P.alpha
  /-- 成键对的非对角元等于共振积分 β / bonded off-diagonal entries equal the resonance integral β -/
  bond_eq : ∀ i j : Fin 3, HMO.chain3Adjacency i j = 1 → HMO.chain3 P i j = P.beta

/-- 【中文】桥前提 B2（单电子近似）：在 Hückel 近似中平均场 `Ĵ − K̂` 被忽略，Fock 算符退化为单电子
算符 `ĥ`。

[English] Bridge premise B2 (one-electron approximation): in the Hückel approximation the mean field
`Ĵ − K̂` is neglected and the Fock operator degenerates to the one-electron operator `ĥ`. -/
structure ZeroMeanFieldBridge (P : HMO.HückelParameters) : Prop where
  /-- Fock 算符等于单电子算符 / the Fock operator equals the one-electron operator -/
  fock_eq : (hückelHF P).fock orbital = hückelOperator P

/-- 【中文】桥前提 B3（轨道映射）：`ψ_+` 是非零的占据 Fock 本征轨道，因而可以作为 HF 的占据自旋轨道。

[English] Bridge premise B3 (orbital mapping): `ψ_+` is a nonzero occupied Fock eigen-orbital, hence
can serve as the HF occupied spin-orbital. -/
structure OccupiedOrbitalBridge (P : HMO.HückelParameters) : Prop where
  /-- `ψ_+` 非零 / `ψ_+` is nonzero -/
  ne_zero : orbital 0 ≠ 0
  /-- `ψ_+` 满足 Fock 本征方程 / `ψ_+` satisfies the Fock eigen-equation -/
  eigen : ∃ ε : ℝ, (hückelHF P).fock orbital (orbital 0) = ε • orbital 0

end ChemRelation
