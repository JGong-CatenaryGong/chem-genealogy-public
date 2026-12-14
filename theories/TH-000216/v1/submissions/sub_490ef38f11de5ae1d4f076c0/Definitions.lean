/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Definitions.lean — 共享对象与本地定义 / shared objects and local definitions

  【中文】本模块定义 Epstein–Nesbet 二阶外部行列式选择模型：
  * `EpsteinNesbetModel Ref Ext` 记录参考空间本征能量 $E_P$、外部行列式对角元
    $H_{II}$、参考–外部耦合矩阵元 $\langle D_I|\hat H|P\rangle$，以及所有分母非零的
    显式前提；
  * `deltaE2` 是二阶能量贡献
    $$\Delta E_I^{(2)}=\sum_{P\in\mathcal P}\frac{|\langle D_I|\hat H|P\rangle|^2}{E_P-H_{II}};$$
  * `connected` 标记与参考空间有非零耦合的外部行列式；
  * `accepts` 是阈值选择准则（$|\Delta E_I^{(2)}|$ 严格大于阈值时接受），
    `selectedConnDet` / `rejectedConnDet` 分别给出被接受 / 被拒绝的连通行列式集合；
  * `ePT2` 是外部二阶估计 $\sum_{I\notin\mathcal P,\ \text{connected}}\Delta E_I^{(2)}$，
    `ePT2Total E0` 给出包含变分参考能量 $E_0$ 的总估计 $E_0+E_{\mathrm{PT2}}$；
  * `FullCIModel` 增加外部–外部耦合块，`quadForm` 与 `dot` 给出扩大行列式空间上的
    二次型与平方范数；`referenceSubspace` / `selectedSubspace` 分别表示参考空间与
    “参考空间 + 被接受外部行列式”的扩大空间；
  * `IsGroundEnergy` 用 Rayleigh 商的整体下界与取等见证表述“基态能量”；
  * 三个具体模型 `modelSingle`、`modelA`、`modelB` 及见证向量用于非平凡性检查
    与反例（二阶估计不是严格误差界；外部–外部耦合被省略）。

  【English】This module defines the Epstein–Nesbet second-order external-determinant
  selection model:
  * `EpsteinNesbetModel Ref Ext` stores the reference-space eigenenergies $E_P$, the
    external diagonal elements $H_{II}$, the reference–external couplings
    $\langle D_I|\hat H|P\rangle$, and the explicit hypothesis that every denominator
    is nonzero;
  * `deltaE2` is the second-order energy contribution
    $$\Delta E_I^{(2)}=\sum_{P\in\mathcal P}\frac{|\langle D_I|\hat H|P\rangle|^2}{E_P-H_{II}};$$
  * `connected` marks external determinants with a nonzero coupling to the reference
    space;
  * `accepts` is the threshold selection rule (a determinant is accepted when
    $|\Delta E_I^{(2)}|$ is strictly above the threshold), while
    `selectedConnDet` / `rejectedConnDet` are the accepted / rejected connected
    determinant sets;
  * `ePT2` is the external second-order estimate
    $\sum_{I\notin\mathcal P,\ \text{connected}}\Delta E_I^{(2)}$, and
    `ePT2Total E0` is the total estimate $E_0+E_{\mathrm{PT2}}$ including the
    variational reference energy $E_0$;
  * `FullCIModel` adds the external–external coupling block; `quadForm` and `dot` are
    the quadratic form and squared norm on the enlarged determinant space;
    `referenceSubspace` / `selectedSubspace` are the reference space and the enlarged
    space “reference plus accepted external determinants”;
  * `IsGroundEnergy` expresses “ground-state energy” by a global lower bound on the
    Rayleigh quotient together with an attaining witness;
  * the concrete models `modelSingle`, `modelA`, and `modelB`, together with witness
    vectors, are used for nontriviality checks and counterexamples (the second-order
    estimate is not a strict error bound; external–external couplings are omitted).
-/
import ChemLean.Kernel.Spectral
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic

open scoped BigOperators
open Classical

namespace SCI

/-- 【中文】Epstein–Nesbet 二阶外部行列式选择模型。`Ref` 是参考行列式空间
（其 Hamiltonian 已对角化，本征能量为 `refEnergy`），`Ext` 是外部行列式类型；
`diag I` 是对角元 $H_{II}$，`coupling I P` 是 $\langle D_I|\hat H|P\rangle$。
`denom_ne` 是卡片明确要求的“所有分母非零”前提。

[English] Epstein–Nesbet second-order external-determinant selection model. `Ref` is
the reference determinant space (its Hamiltonian is diagonalized, with eigenenergies
`refEnergy`), `Ext` is the external determinant type; `diag I` is the diagonal element
$H_{II}$ and `coupling I P` is $\langle D_I|\hat H|P\rangle$. `denom_ne` is the
card's explicit “every denominator is nonzero” hypothesis. -/
structure EpsteinNesbetModel (Ref Ext : Type*) [Fintype Ref] [Fintype Ext] where
  refEnergy : Ref → ℝ
  diag : Ext → ℝ
  coupling : Ext → Ref → ℝ
  denom_ne : ∀ (I : Ext) (P : Ref), refEnergy P - diag I ≠ 0
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "ΔE_I^(2)"
    unit := "coherent-SI or Hartree"
    reference := "Epstein–Nesbet external determinant selection" }

namespace EpsteinNesbetModel

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

/-- 【中文】外部行列式 `I` 的 Epstein–Nesbet 二阶能量贡献
$$\Delta E_I^{(2)}=\sum_{P}\frac{(\text{coupling }I\,P)^2}{E_P-H_{II}}.$$
[English] Epstein–Nesbet second-order energy contribution of the external determinant
`I`:
$$\Delta E_I^{(2)}=\sum_{P}\frac{(\text{coupling }I\,P)^2}{E_P-H_{II}}.$$ -/
noncomputable def deltaE2 (M : EpsteinNesbetModel Ref Ext) (I : Ext) : ℝ :=
  ∑ P : Ref, (M.coupling I P) ^ 2 / (M.refEnergy P - M.diag I)

/-- 【中文】外部行列式 `I` 与参考空间连通：存在 `P` 使耦合矩阵元非零。
[English] The external determinant `I` is connected to the reference space: there
exists `P` with nonzero coupling matrix element. -/
def connected (M : EpsteinNesbetModel Ref Ext) (I : Ext) : Prop :=
  ∃ P : Ref, M.coupling I P ≠ 0

/-- 【中文】选择准则：阈值 `θ` 接受 `I` 当且仅当 $|\Delta E_I^{(2)}|>\theta$。
[English] Selection rule: threshold `θ` accepts `I` iff
$|\Delta E_I^{(2)}|>\theta$. -/
def accepts (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) : Prop :=
  θ < |M.deltaE2 I|

/-- 【中文】所有连通外部行列式组成的有限集。
[English] The finite set of all connected external determinants. -/
noncomputable def connectedDet (M : EpsteinNesbetModel Ref Ext) : Finset Ext :=
  Finset.univ.filter (fun I => M.connected I)

/-- 【中文】被选择准则接受的连通外部行列式集合。
[English] The set of connected external determinants accepted by the selection rule. -/
noncomputable def selectedConnDet (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) : Finset Ext :=
  M.connectedDet.filter (fun I => M.accepts θ I)

/-- 【中文】被选择准则拒绝的连通外部行列式集合。
[English] The set of connected external determinants rejected by the selection rule. -/
noncomputable def rejectedConnDet (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) : Finset Ext :=
  M.connectedDet.filter (fun I => ¬ M.accepts θ I)

/-- 【中文】外部二阶估计
$$E_{\mathrm{PT2}}=\sum_{I\in\text{connected}}\Delta E_I^{(2)},$$
只计入与参考空间连通的外部行列式。
[English] External second-order estimate
$$E_{\mathrm{PT2}}=\sum_{I\in\text{connected}}\Delta E_I^{(2)},$$
summed only over external determinants connected to the reference space. -/
noncomputable def ePT2 (M : EpsteinNesbetModel Ref Ext) : ℝ :=
  ∑ I ∈ M.connectedDet, M.deltaE2 I

/-- 【中文】包含变分参考能量 `E0` 的总二阶估计 $E_0+E_{\mathrm{PT2}}$。
[English] Total second-order estimate $E_0+E_{\mathrm{PT2}}$ including the variational
reference energy `E0`. -/
noncomputable def ePT2Total (M : EpsteinNesbetModel Ref Ext) (E0 : ℝ) : ℝ :=
  E0 + M.ePT2

end EpsteinNesbetModel

/-- 【中文】带外部–外部耦合块的全 CI 模型。除 `EpsteinNesbetModel` 的数据外，
`externalCoupling I J` 记录两个外部行列式之间的 Hamiltonian 矩阵元；Hamiltonian 的
Hermite 性由 `externalCoupling_symm` 显式给出。
[English] Full-CI model with an external–external coupling block. Besides the
`EpsteinNesbetModel` data, `externalCoupling I J` stores the Hamiltonian matrix element
between two external determinants; Hermiticity of the Hamiltonian is made explicit by
`externalCoupling_symm`. -/
structure FullCIModel (Ref Ext : Type*) [Fintype Ref] [Fintype Ext] where
  refEnergy : Ref → ℝ
  diag : Ext → ℝ
  coupling : Ext → Ref → ℝ
  denom_ne : ∀ (I : Ext) (P : Ref), refEnergy P - diag I ≠ 0
  externalCoupling : Ext → Ext → ℝ
  externalCoupling_symm : ∀ I J : Ext, externalCoupling I J = externalCoupling J I
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "H"
    unit := "coherent-SI or Hartree"
    reference := "full-CI Hamiltonian in the reference-plus-external determinant basis" }

namespace FullCIModel

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

/-- 【中文】遗忘外部–外部耦合块，得到 Epstein–Nesbet 选择模型。
[English] Forget the external–external coupling block to obtain the Epstein–Nesbet
selection model. -/
def toEN (M : FullCIModel Ref Ext) : EpsteinNesbetModel Ref Ext where
  refEnergy := M.refEnergy
  diag := M.diag
  coupling := M.coupling
  denom_ne := M.denom_ne
  convention := M.convention

/-- 【中文】外部二阶估计；它按定义只依赖参考数据，不依赖外部–外部耦合块。
[English] The external second-order estimate; by definition it depends only on the
reference data and not on the external–external coupling block. -/
noncomputable def ePT2 (M : FullCIModel Ref Ext) : ℝ := M.toEN.ePT2

/-- 【中文】扩大行列式空间上的平方范数 $\sum_i x_i^2$。
[English] Squared norm $\sum_i x_i^2$ on the enlarged determinant space. -/
noncomputable def dot (x : Ref ⊕ Ext → ℝ) : ℝ := ∑ i, x i ^ 2

/-- 【中文】全 CI Hamiltonian 在参考–外部行列式基下的二次型：参考块取对角形式
（卡片要求参考空间 Hamiltonian 已对角化），外部块取 `diag` 与 `externalCoupling`，
参考–外部块取 `coupling`。
[English] Quadratic form of the full-CI Hamiltonian in the reference-plus-external
determinant basis: the reference block is diagonal (the card requires the reference-space
Hamiltonian to be diagonalized), the external block uses `diag` and
`externalCoupling`, and the reference–external block uses `coupling`. -/
noncomputable def quadForm (M : FullCIModel Ref Ext) (x : Ref ⊕ Ext → ℝ) : ℝ :=
  (∑ P : Ref, M.refEnergy P * (x (Sum.inl P)) ^ 2)
  + (∑ I : Ext, M.diag I * (x (Sum.inr I)) ^ 2)
  + 2 * (∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P))
  + (∑ I : Ext, ∑ J : Ext,
      M.externalCoupling I J * x (Sum.inr I) * x (Sum.inr J))

/-- 【中文】参考子空间：所有外部分量为零的向量。
[English] Reference subspace: vectors whose external components all vanish. -/
def referenceSubspace (_M : FullCIModel Ref Ext) : Submodule ℝ (Ref ⊕ Ext → ℝ) where
  carrier := {x | ∀ I : Ext, x (Sum.inr I) = 0}
  zero_mem' := by intro I; rfl
  add_mem' := by
    intro x y hx hy I
    simp [hx I, hy I]
  smul_mem' := by
    intro c x hx I
    simp [hx I]

/-- 【中文】扩大变分空间：参考空间加上被阈值 `θ` 接受的外部行列式；被拒绝的外部
行列式分量必须为零。
[English] Enlarged variational space: the reference space plus the external
determinants accepted at threshold `θ`; components on rejected external determinants
must vanish. -/
def selectedSubspace (M : FullCIModel Ref Ext) (θ : ℝ) :
    Submodule ℝ (Ref ⊕ Ext → ℝ) where
  carrier := {x | ∀ I : Ext, ¬ M.toEN.accepts θ I → x (Sum.inr I) = 0}
  zero_mem' := by intro I _; rfl
  add_mem' := by
    intro x y hx hy I hI
    simp [hx I hI, hy I hI]
  smul_mem' := by
    intro c x hx I hI
    simp [hx I hI]

end FullCIModel

/-- 【中文】`IsGroundEnergy Q dot E` 表示：在所有非零向量上，二次型 `Q` 的 Rayleigh
商都不低于 `E`，并且存在非零向量取到 `E`。因此 `E` 是扩大空间（或全空间）的
Rayleigh 商基态能量。
[English] `IsGroundEnergy Q dot E` means: on every nonzero vector, the Rayleigh
quotient of the quadratic form `Q` is at least `E`, and some nonzero vector attains
`E`. Thus `E` is the Rayleigh-quotient ground energy on the enlarged (or full) space. -/
def IsGroundEnergy {α : Type*} (Q dot : (α → ℝ) → ℝ) (E : ℝ) : Prop :=
  (∀ x, x ≠ 0 → E * dot x ≤ Q x) ∧ ∃ x, x ≠ 0 ∧ Q x = E * dot x

/-- 【中文】`IsGroundEnergyOn Q dot S E` 是 `IsGroundEnergy` 在子集 `S` 上的版本：
`E` 是 `S` 中非零向量 Rayleigh 商的下界，并在 `S` 中取到。用于比较参考子空间与
全空间的变分能量。
[English] `IsGroundEnergyOn Q dot S E` is the subset version of `IsGroundEnergy`:
`E` is a lower bound for the Rayleigh quotients of nonzero vectors in `S`, and is
attained in `S`. It is used to compare the variational energies of the reference
subspace and the full space. -/
def IsGroundEnergyOn {α : Type*} (Q dot : (α → ℝ) → ℝ) (S : Set (α → ℝ)) (E : ℝ) : Prop :=
  (∀ x ∈ S, x ≠ 0 → E * dot x ≤ Q x) ∧ ∃ x ∈ S, x ≠ 0 ∧ Q x = E * dot x

/-! ### 具体模型与见证向量 / Concrete models and witness vectors -/

/-- 【中文】单外部行列式模型：$E_P=0$、$H_{II}=-3$、$\langle D|\hat H|P\rangle=2$。
二阶估计为 $2^2/(0-(-3))=4/3$，而精确 $2\times2$ 基态能量为 $-4$；这是“二阶估计不是
严格误差界”的具体见证。
[English] Single-external-determinant model: $E_P=0$, $H_{II}=-3$,
$\langle D|\hat H|P\rangle=2$. The second-order estimate is
$2^2/(0-(-3))=4/3$, while the exact $2\times2$ ground-state energy is $-4$; this is
the concrete witness that the second-order estimate is not a strict error bound. -/
noncomputable def modelSingle : FullCIModel Unit Unit where
  refEnergy := fun _ => 0
  diag := fun _ => -3
  coupling := fun _ _ => 2
  denom_ne := by intro I P; norm_num
  externalCoupling := fun _ _ => 0
  externalCoupling_symm := by intro I J; rfl

/-- 【中文】双外部行列式模型 A：两个外部行列式的对角元均为 $1$、与参考态的耦合均
为 $1$，外部–外部耦合为零。二阶估计为 $2\cdot 1^2/(0-1)=-2$，精确基态能量为 $-1$。
[English] Two-external-determinant model A: both external diagonals are $1$, both
couplings to the reference state are $1$, and the external–external coupling vanishes.
The second-order estimate is $2\cdot 1^2/(0-1)=-2$, and the exact ground-state energy
is $-1$. -/
noncomputable def modelA : FullCIModel Unit (Fin 2) where
  refEnergy := fun _ => 0
  diag := fun _ => 1
  coupling := fun _ _ => 1
  denom_ne := by intro I P; norm_num
  externalCoupling := fun _ _ => 0
  externalCoupling_symm := by intro I J; rfl

/-- 【中文】双外部行列式模型 B：参考数据与模型 A 完全相同（因此二阶估计同样是
$-2$），但外部–外部耦合为 $5/2$；精确基态能量为 $-3/2$。两模型说明 $E_{\mathrm{PT2}}$
不能决定全 CI 基态能量，即它省略了外部行列式之间的耦合。
[English] Two-external-determinant model B: the reference data are identical to model A
(hence the second-order estimate is again $-2$), but the external–external coupling is
$5/2$; the exact ground-state energy is $-3/2$. The two models show that
$E_{\mathrm{PT2}}$ cannot determine the full-CI ground-state energy, i.e. it omits the
couplings among external determinants. -/
noncomputable def modelB : FullCIModel Unit (Fin 2) where
  refEnergy := fun _ => 0
  diag := fun _ => 1
  coupling := fun _ _ => 1
  denom_ne := by intro I P; norm_num
  externalCoupling := fun I J => if I = J then 0 else 5 / 2
  externalCoupling_symm := by
    intro I J
    by_cases h : I = J
    · subst h; simp
    · simp [h, Ne.symm h]

/-- 【中文】`modelSingle` 的取等见证向量 $(x_{\mathrm{ref}},x_{\mathrm{ext}})=(1,-2)$。
[English] Equality witness vector for `modelSingle`:
$(x_{\mathrm{ref}},x_{\mathrm{ext}})=(1,-2)$. -/
def vecSingle : Unit ⊕ Unit → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -2

/-- 【中文】`modelSingle` 参考子空间的取等见证向量 $(x_{\mathrm{ref}},x_{\mathrm{ext}})=(1,0)$。
[English] Equality witness vector for the reference subspace of `modelSingle`:
$(x_{\mathrm{ref}},x_{\mathrm{ext}})=(1,0)$. -/
def vecSingleRef : Unit ⊕ Unit → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- 【中文】`modelA` 的取等见证向量 $(x_{\mathrm{ref}},x_{\mathrm{ext},1},x_{\mathrm{ext},2})
=(-2,1,1)$。
[English] Equality witness vector for `modelA`:
$(x_{\mathrm{ref}},x_{\mathrm{ext},1},x_{\mathrm{ext},2})=(-2,1,1)$. -/
def vecA : Unit ⊕ Fin 2 → ℝ
  | Sum.inl _ => -2
  | Sum.inr 0 => 1
  | Sum.inr 1 => 1

/-- 【中文】`modelB` 的取等见证向量 $(x_{\mathrm{ref}},x_{\mathrm{ext},1},x_{\mathrm{ext},2})
=(0,1,-1)$。
[English] Equality witness vector for `modelB`:
$(x_{\mathrm{ref}},x_{\mathrm{ext},1},x_{\mathrm{ext},2})=(0,1,-1)$. -/
def vecB : Unit ⊕ Fin 2 → ℝ
  | Sum.inl _ => 0
  | Sum.inr 0 => 1
  | Sum.inr 1 => -1

end SCI
