import ChemLean.Kernel.Spectral
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic

/-!
Interface copy of right theory TH-000216 (version 1, submission sub_490ef38f11de5ae1d4f076c0).
Declarations and signatures are unchanged.
-/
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

/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs/Core.lean — 选择准则与二阶尾项的代数定理 /
  algebraic theorems for the selection rule and the second-order tail

  【中文】本模块证明：
  * `accepts_iff` / `not_accepts_iff`：阈值选择准则与其否定的精确刻画；
  * `accepts_mono`：阈值增大时接受集只会缩小（单调性）；
  * `deltaE2_nonpos_of_diag_gt` / `deltaE2_nonneg_of_diag_lt`：二阶贡献的符号由
    所有分母的符号决定，而不是恒为负；
  * `rejected_residual_abs_sum_le`：被拒绝的连通外部行列式的二阶贡献之和的绝对值
    不超过“阈值 × 被拒绝行列式个数”。这是选择准则对剩余二阶误差的直接控制，
    也是主定理；
  * `ePT2_split`：外部二阶估计可拆成“被接受部分 + 被拒绝部分”；
  * `ePT2Total_eq`：总估计 $E_0+E_{\mathrm{PT2}}$ 的定义展开。

  【English】This module proves:
  * `accepts_iff` / `not_accepts_iff`: exact characterizations of the threshold rule
    and its negation;
  * `accepts_mono`: increasing the threshold can only shrink the accepted set
    (monotonicity);
  * `deltaE2_nonpos_of_diag_gt` / `deltaE2_nonneg_of_diag_lt`: the sign of the
    second-order contribution is determined by the signs of all denominators, not
    universally negative;
  * `rejected_residual_abs_sum_le`: the absolute value of the sum of second-order
    contributions of rejected connected external determinants is at most
    “threshold × number of rejected determinants”. This is the direct control of the
    residual second-order error by the selection rule, and is the main theorem;
  * `ePT2_split`: the external second-order estimate splits into an accepted part and
    a rejected part;
  * `ePT2Total_eq`: definitional unfolding of the total estimate
    $E_0+E_{\mathrm{PT2}}$.
-/

open scoped BigOperators
open Classical

namespace SCI
namespace Internal

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

theorem accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    M.accepts θ I ↔ θ < |M.deltaE2 I| :=
  Iff.rfl

theorem not_accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    ¬ M.accepts θ I ↔ |M.deltaE2 I| ≤ θ :=
  not_lt

theorem accepts_mono (M : EpsteinNesbetModel Ref Ext) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (I : Ext) (hacc : M.accepts θ₂ I) : M.accepts θ₁ I :=
  lt_of_le_of_lt h hacc

theorem deltaE2_nonpos_of_diag_gt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.refEnergy P < M.diag I) : M.deltaE2 I ≤ 0 := by
  unfold EpsteinNesbetModel.deltaE2
  apply Finset.sum_nonpos
  intro P _
  have hden : M.refEnergy P - M.diag I < 0 := sub_neg.mpr (h P)
  exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hden)

theorem deltaE2_nonneg_of_diag_lt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.diag I < M.refEnergy P) : 0 ≤ M.deltaE2 I := by
  unfold EpsteinNesbetModel.deltaE2
  apply Finset.sum_nonneg
  intro P _
  have hden : 0 < M.refEnergy P - M.diag I := sub_pos.mpr (h P)
  exact div_nonneg (sq_nonneg _) (le_of_lt hden)

/-- 【中文】主定理：被选择准则拒绝的连通外部行列式，其二阶贡献之和的绝对值不超过
阈值乘以被拒绝行列式的个数：
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$
[English] Main theorem: for connected external determinants rejected by the selection
rule, the absolute value of their total second-order contribution is at most the
threshold times the number of rejected determinants:
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$ -/
theorem rejected_residual_abs_sum_le (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    |∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I| ≤ θ * (M.rejectedConnDet θ).card := by
  calc
    |∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I|
        ≤ ∑ I ∈ M.rejectedConnDet θ, |M.deltaE2 I| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ M.rejectedConnDet θ, θ := by
          apply Finset.sum_le_sum
          intro I hI
          have hrej : ¬ M.accepts θ I := (Finset.mem_filter.mp hI).2
          exact le_of_not_gt hrej
    _ = θ * (M.rejectedConnDet θ).card := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- 【中文】外部二阶估计的分解：
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$
[English] Decomposition of the external second-order estimate:
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$ -/
theorem ePT2_split (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    M.ePT2 = (∑ I ∈ M.selectedConnDet θ, M.deltaE2 I)
      + ∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I := by
  unfold EpsteinNesbetModel.ePT2 EpsteinNesbetModel.selectedConnDet
    EpsteinNesbetModel.rejectedConnDet
  rw [Finset.sum_filter_add_sum_filter_not]

theorem ePT2Total_eq (M : EpsteinNesbetModel Ref Ext) (E0 : ℝ) :
    M.ePT2Total E0 = E0 + M.ePT2 :=
  rfl

end Internal
end SCI

/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs/Variational.lean — 变分上界与 Rayleigh 商基态 /
  variational upper bound and the Rayleigh-quotient ground state

  【中文】本模块把卡片中“所选子空间的变分能量仍是全 CI 基态能量的上界”形式化为
  有限维内积空间上的 Rayleigh 商定理：
  * `variational_selected_subspace_ge_ground`：全空间 Rayleigh 商的下确界不超过任意
    非平凡子空间 Rayleigh 商的下确界，即子空间变分能量 $E_{\mathrm{sel}}$ 满足
    $E_{\mathrm{FCI}}\le E_{\mathrm{sel}}$；
  * `variational_enlargement_le`：若参考空间 $R$ 包含于扩大空间 $S$，则
    $E_S\le E_R$，即加入被接受的行列式只会降低（或保持）变分能量；
  * `variational_ground_is_eigenvalue`：在有限维情形，Rayleigh 商的下确界确为
    Hamiltonian 的本征值（基态能量），从而“对角化扩大空间”得到的就是该变分能量；
  * `referenceSubspace_le_selectedSubspace`：参考子空间包含于带选择准则的扩大子空间。

  【English】This module formalizes the card's statement that “the variational energy
  of the selected subspace remains an upper bound to the ground-state full-CI energy”
  as Rayleigh-quotient theorems on a finite-dimensional inner product space:
  * `variational_selected_subspace_ge_ground`: the infimum of the Rayleigh quotient on
    the full space is at most its infimum on any nontrivial subspace, i.e. the subspace
    variational energy $E_{\mathrm{sel}}$ satisfies
    $E_{\mathrm{FCI}}\le E_{\mathrm{sel}}$;
  * `variational_enlargement_le`: if the reference space $R$ is contained in the
    enlarged space $S$, then $E_S\le E_R$, i.e. adding accepted determinants can only
    lower (or preserve) the variational energy;
  * `variational_ground_is_eigenvalue`: in finite dimension the infimum of the Rayleigh
    quotient is indeed an eigenvalue of the Hamiltonian (the ground-state energy), so
    “diagonalizing the enlarged space” produces exactly this variational energy;
  * `referenceSubspace_le_selectedSubspace`: the reference subspace is contained in the
    selection-rule enlarged subspace.
-/

open scoped BigOperators
open Classical

set_option linter.style.haveILetI false

namespace SCI
namespace Internal

/-- 【中文】内积空间中非零向量子类型的非空性（由 `Nontrivial` 得到）。
[English] Nonemptiness of the subtype of nonzero vectors in an inner product space
(from `Nontrivial`). -/
theorem nonempty_nonzero_subtype {E : Type*} [Zero E] [Nontrivial E] :
    Nonempty {x : E // x ≠ 0} := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  by_cases hx : x = 0
  · exact ⟨⟨y, by simpa [hx] using hxy.symm⟩⟩
  · exact ⟨⟨x, hx⟩⟩

/-- 【中文】子模的非零向量子类型非空性（由 `Nontrivial` 得到）。
[English] Nonemptiness of the subtype of nonzero vectors of a submodule (from
`Nontrivial`). -/
theorem nonempty_nonzero_submodule {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Submodule ℝ E) [Nontrivial S] : Nonempty {x : S // x ≠ 0} := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  by_cases hx : x = 0
  · exact ⟨⟨y, by simpa [hx] using hxy.symm⟩⟩
  · exact ⟨⟨x, hx⟩⟩

/-- 【中文】变分上界（主定理）：设 `T` 是实内积空间上的连续线性算子，`S` 是非平凡
子空间。则全空间 Rayleigh 商的下确界不超过 `S` 上 Rayleigh 商的下确界：
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
在全 CI 语境中，左边是全 CI 基态能量，右边是所选子空间对角化得到的变分能量。

[English] Variational upper bound (main theorem): let `T` be a continuous linear
operator on a real inner product space and `S` a nontrivial subspace. Then the
infimum of the Rayleigh quotient over the full space is at most its infimum over
`S`:
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
In the full-CI setting the left side is the full-CI ground-state energy and the right
side is the variational energy obtained by diagonalizing the selected subspace. -/
theorem variational_selected_subspace_ge_ground
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (S : Submodule ℝ E) [Nontrivial E] [Nontrivial S] :
    (⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient (x : E))
      ≤ (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E)) := by
  haveI : Nonempty {x : E // x ≠ 0} := nonempty_nonzero_subtype
  haveI : Nonempty {x : S // x ≠ 0} := nonempty_nonzero_submodule S
  have hbdd : BddBelow
      (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient (x : E)) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm (x : E))
  apply le_ciInf
  intro s
  exact ciInf_le hbdd ⟨(s.1 : E), by simpa using s.2⟩

/-- 【中文】扩大变分空间只会降低变分能量：若 `R ≤ S`（参考空间包含于扩大空间），
则 $E_S\le E_R$。
[English] Enlarging the variational space can only lower the variational energy: if
`R ≤ S` (the reference space is contained in the enlarged space), then
$E_S\le E_R$. -/
theorem variational_enlargement_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (R S : Submodule ℝ E) (hRS : R ≤ S)
    [Nontrivial R] [Nontrivial S] :
    (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E))
      ≤ (⨅ x : {x : R // x ≠ 0}, T.rayleighQuotient ((x : R) : E)) := by
  haveI : Nonempty {x : S // x ≠ 0} := nonempty_nonzero_submodule S
  haveI : Nonempty {x : R // x ≠ 0} := nonempty_nonzero_submodule R
  have hbdd : BddBelow
      (Set.range fun x : {x : S // x ≠ 0} => T.rayleighQuotient ((x : S) : E)) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm ((x : S) : E))
  apply le_ciInf
  intro r
  have hmem : (r.1 : E) ∈ S := hRS r.1.property
  exact ciInf_le hbdd ⟨(⟨(r.1 : E), hmem⟩ : S), by simpa using r.2⟩

/-- 【中文】有限维情形下，Rayleigh 商的下确界是 Hamiltonian 的本征值，即基态能量。
[English] In finite dimension, the infimum of the Rayleigh quotient is an eigenvalue
of the Hamiltonian, i.e. the ground-state energy. -/
theorem variational_ground_is_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    Module.End.HasEigenvalue T
      (⨅ x : {x : E // x ≠ 0},
        (inner ℝ (T (x : E)) (x : E) / ‖(x : E)‖ ^ 2 : ℝ)) := by
  simpa [LinearMap.IsSymmetric, ContinuousLinearMap.coe_coe] using
    (LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional (𝕜 := ℝ) (T := T) hT)

/-- 【中文】参考子空间包含于带选择准则的扩大子空间。
[English] The reference subspace is contained in the selection-rule enlarged
subspace. -/
theorem referenceSubspace_le_selectedSubspace
    {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : FullCIModel Ref Ext) (θ : ℝ) :
    M.referenceSubspace ≤ M.selectedSubspace θ := by
  intro x hx I _
  exact hx I

end Internal
end SCI

/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs/Examples.lean — 具体模型、精确基态能量与反例 /
  concrete models, exact ground-state energies, and counterexamples

  【中文】本模块给出三个可以完全手算的有限矩阵模型：
  * `modelSingle`：$2\times2$ 矩阵 $\begin{pmatrix}0&2\\2&-3\end{pmatrix}$，二阶估计
    $4/3$，精确基态能量 $-4$；说明二阶估计可能给出与真实相关能相反的符号，因而
    不是严格的误差界；
  * `modelA` / `modelB`：两个 $3\times3$ 模型共享全部参考数据（$E_P=0$、$H_{II}=1$、
    耦合 $1$），因而 $E_{\mathrm{PT2}}=-2$ 完全相同；但外部–外部耦合分别为 $0$ 与
    $5/2$，精确基态能量分别为 $-1$ 与 $-3/2$。这说明 $E_{\mathrm{PT2}}$ 省略了外部
    行列式之间的耦合，不能单独决定全 CI 基态能量。
  精确基态能量通过平方和（SOS）证书证明：例如 `modelSingle` 的全 CI 二次型满足
  $Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2\ge0$，且在
  $(1,-2)$ 取等。

  【English】This module gives three finite-matrix models that can be computed by hand:
  * `modelSingle`: the $2\times2$ matrix $\begin{pmatrix}0&2\\2&-3\end{pmatrix}$,
    second-order estimate $4/3$, exact ground-state energy $-4$; the estimate can have
    the opposite sign to the true correlation energy and hence is not a strict error
    bound;
  * `modelA` / `modelB`: two $3\times3$ models sharing all reference data
    ($E_P=0$, $H_{II}=1$, coupling $1$), hence the same
    $E_{\mathrm{PT2}}=-2$; but the external–external couplings are $0$ and $5/2$, and
    the exact ground-state energies are $-1$ and $-3/2$. Thus
    $E_{\mathrm{PT2}}$ omits the couplings among external determinants and cannot by
    itself determine the full-CI ground-state energy.
  The exact ground-state energies are certified by sum-of-squares (SOS) identities:
  for example the full-CI quadratic form of `modelSingle` satisfies
  $Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2\ge0$, with equality at
  $(1,-2)$.
-/

open scoped BigOperators
open Classical

namespace SCI
namespace Internal

/-! ### 坐标展开 / Coordinate expansions -/

theorem dot_unit_unit (x : Unit ⊕ Unit → ℝ) :
    FullCIModel.dot x = x (Sum.inl ()) ^ 2 + x (Sum.inr ()) ^ 2 := by
  simp [FullCIModel.dot, Fintype.sum_sum_type, Finset.univ_unique]

theorem quadForm_modelSingle (x : Unit ⊕ Unit → ℝ) :
    FullCIModel.quadForm modelSingle x =
      -3 * x (Sum.inr ()) ^ 2 + 4 * x (Sum.inl ()) * x (Sum.inr ()) := by
  simp [FullCIModel.quadForm, modelSingle, Finset.univ_unique]
  ring

theorem dot_unit_fin2 (x : Unit ⊕ Fin 2 → ℝ) :
    FullCIModel.dot x =
      x (Sum.inl ()) ^ 2 + x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 := by
  simp [FullCIModel.dot, Fintype.sum_sum_type, Finset.univ_unique, Fin.sum_univ_two]
  ring

theorem quadForm_modelA (x : Unit ⊕ Fin 2 → ℝ) :
    FullCIModel.quadForm modelA x =
      x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2
        + 2 * x (Sum.inl ()) * x (Sum.inr 0)
        + 2 * x (Sum.inl ()) * x (Sum.inr 1) := by
  simp [FullCIModel.quadForm, modelA, Finset.univ_unique, Fin.sum_univ_two]
  ring

theorem quadForm_modelB (x : Unit ⊕ Fin 2 → ℝ) :
    FullCIModel.quadForm modelB x =
      x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2
        + 2 * x (Sum.inl ()) * x (Sum.inr 0)
        + 2 * x (Sum.inl ()) * x (Sum.inr 1)
        + 5 * x (Sum.inr 0) * x (Sum.inr 1) := by
  simp [FullCIModel.quadForm, modelB, Finset.univ_unique, Fin.sum_univ_two]
  ring

/-! ### 二阶估计的具体值 / Concrete values of the second-order estimate -/

theorem modelSingle_connectedDet : modelSingle.toEN.connectedDet = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro I _
  exact ⟨(), by simp [FullCIModel.toEN, modelSingle]⟩

theorem modelA_connectedDet : modelA.toEN.connectedDet = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro I _
  exact ⟨(), by simp [FullCIModel.toEN, modelA]⟩

theorem modelB_connectedDet : modelB.toEN.connectedDet = Finset.univ := by
  apply Finset.filter_true_of_mem
  intro I _
  exact ⟨(), by simp [FullCIModel.toEN, modelB]⟩

theorem modelA_deltaE2 (I : Fin 2) : modelA.toEN.deltaE2 I = -1 := by
  simp [FullCIModel.toEN, EpsteinNesbetModel.deltaE2, modelA]

theorem modelB_deltaE2 (I : Fin 2) : modelB.toEN.deltaE2 I = -1 := by
  simp [FullCIModel.toEN, EpsteinNesbetModel.deltaE2, modelB]

theorem modelSingle_ePT2 : FullCIModel.ePT2 modelSingle = 4 / 3 := by
  change modelSingle.toEN.ePT2 = 4 / 3
  simp [FullCIModel.toEN, EpsteinNesbetModel.ePT2, EpsteinNesbetModel.connectedDet,
    EpsteinNesbetModel.connected, EpsteinNesbetModel.deltaE2, modelSingle]
  norm_num

theorem modelA_ePT2 : FullCIModel.ePT2 modelA = -2 := by
  unfold FullCIModel.ePT2
  rw [EpsteinNesbetModel.ePT2, modelA_connectedDet, Fin.sum_univ_two]
  rw [modelA_deltaE2 0, modelA_deltaE2 1]
  norm_num

theorem modelB_ePT2 : FullCIModel.ePT2 modelB = -2 := by
  unfold FullCIModel.ePT2
  rw [EpsteinNesbetModel.ePT2, modelB_connectedDet, Fin.sum_univ_two]
  rw [modelB_deltaE2 0, modelB_deltaE2 1]
  norm_num

/-! ### 精确基态能量 / Exact ground-state energies -/

theorem vecSingle_ne_zero : vecSingle ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inl ())
  norm_num [vecSingle] at h1

theorem vecA_ne_zero : vecA ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inl ())
  norm_num [vecA] at h1

theorem vecB_ne_zero : vecB ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inr 0)
  norm_num [vecB] at h1

/-- 【中文】`modelSingle` 的精确基态能量为 $-4$。证明使用平方和恒等式
$Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2$，并在 $(1,-2)$ 取等。
[English] The exact ground-state energy of `modelSingle` is $-4$. The proof uses the
sum-of-squares identity
$Q(x)+4\|x\|^2=(2x_{\mathrm{ref}}+x_{\mathrm{ext}})^2$, with equality at $(1,-2)$. -/
theorem modelSingle_ground :
    IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot (-4) := by
  constructor
  · intro x _
    rw [quadForm_modelSingle, dot_unit_unit]
    nlinarith [sq_nonneg (2 * x (Sum.inl ()) + x (Sum.inr ()))]
  · refine ⟨vecSingle, vecSingle_ne_zero, ?_⟩
    simp [quadForm_modelSingle, dot_unit_unit, vecSingle]
    norm_num

/-- 【中文】`modelA` 的精确基态能量为 $-1$。证明使用平方和恒等式
$Q(x)+\|x\|^2=(x_{\mathrm{ref}}+x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2
 +(x_{\mathrm{ext},1}-x_{\mathrm{ext},2})^2$，并在 $(-2,1,1)$ 取等。
[English] The exact ground-state energy of `modelA` is $-1$. The proof uses the
sum-of-squares identity
$Q(x)+\|x\|^2=(x_{\mathrm{ref}}+x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2
 +(x_{\mathrm{ext},1}-x_{\mathrm{ext},2})^2$, with equality at $(-2,1,1)$. -/
theorem modelA_ground :
    IsGroundEnergy (FullCIModel.quadForm modelA) FullCIModel.dot (-1) := by
  constructor
  · intro x _
    rw [quadForm_modelA, dot_unit_fin2]
    nlinarith [sq_nonneg (x (Sum.inl ()) + x (Sum.inr 0) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inr 0) - x (Sum.inr 1))]
  · refine ⟨vecA, vecA_ne_zero, ?_⟩
    simp [quadForm_modelA, dot_unit_fin2, vecA]
    norm_num

/-- 【中文】`modelB` 的精确基态能量为 $-3/2$。证明使用平方和恒等式
$$Q(x)+\tfrac32\|x\|^2
  =\tfrac32\left(x_{\mathrm{ref}}+\tfrac23(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})\right)^2
   +\tfrac{11}{6}(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2,$$
并在 $(0,1,-1)$ 取等。
[English] The exact ground-state energy of `modelB` is $-3/2$. The proof uses the
sum-of-squares identity
$$Q(x)+\tfrac32\|x\|^2
  =\tfrac32\left(x_{\mathrm{ref}}+\tfrac23(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})\right)^2
   +\tfrac{11}{6}(x_{\mathrm{ext},1}+x_{\mathrm{ext},2})^2,$$
with equality at $(0,1,-1)$. -/
theorem modelB_ground :
    IsGroundEnergy (FullCIModel.quadForm modelB) FullCIModel.dot (-3 / 2) := by
  constructor
  · intro x _
    rw [quadForm_modelB, dot_unit_fin2]
    nlinarith [sq_nonneg (x (Sum.inl ()) + (2 / 3) * (x (Sum.inr 0) + x (Sum.inr 1))),
      sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1))]
  · refine ⟨vecB, vecB_ne_zero, ?_⟩
    simp [quadForm_modelB, dot_unit_fin2, vecB]
    norm_num

/-! ### 反例：二阶估计不是严格误差界 / Counterexamples: PT2 is not a strict error bound -/

/-- 【中文】存在一个模型，其外部二阶估计为 $+4/3$，而精确全 CI 基态能量为 $-4$。
因此 $E_0+E_{\mathrm{PT2}}$ 不是全 CI 能量的严格下界，也不能作为有保证的误差证书。
[English] There exists a model whose external second-order estimate is $+4/3$ while the
exact full-CI ground-state energy is $-4$. Hence $E_0+E_{\mathrm{PT2}}$ is not a strict
lower bound for the full-CI energy and cannot serve as a guaranteed error
certificate. -/
theorem ePT2_not_a_bound :
    ∃ (M : FullCIModel Unit Unit) (E_gs : ℝ),
      IsGroundEnergy (FullCIModel.quadForm M) FullCIModel.dot E_gs ∧
      FullCIModel.ePT2 M = 4 / 3 ∧ E_gs = -4 ∧ E_gs < FullCIModel.ePT2 M := by
  refine ⟨modelSingle, -4, modelSingle_ground, modelSingle_ePT2, rfl, ?_⟩
  rw [modelSingle_ePT2]
  norm_num

/-- 【中文】存在两个外部–外部耦合不同、但参考数据完全相同的模型，它们的
$E_{\mathrm{PT2}}$ 相同（$-2$），精确基态能量却不同（$-1$ 与 $-3/2$）。这形式化了
“二阶估计省略了所选外部行列式之间的耦合”。
[English] There exist two models with different external–external couplings but
identical reference data whose $E_{\mathrm{PT2}}$ values coincide ($-2$) while their
exact ground-state energies differ ($-1$ and $-3/2$). This formalizes the statement
that the second-order estimate omits the couplings among selected external
determinants. -/
theorem ePT2_omits_external_coupling :
    ∃ (MA MB : FullCIModel Unit (Fin 2)) (EA EB : ℝ),
      FullCIModel.ePT2 MA = FullCIModel.ePT2 MB ∧
      IsGroundEnergy (FullCIModel.quadForm MA) FullCIModel.dot EA ∧
      IsGroundEnergy (FullCIModel.quadForm MB) FullCIModel.dot EB ∧
      EA ≠ EB := by
  refine ⟨modelA, modelB, -1, -3 / 2, ?_, modelA_ground, modelB_ground, ?_⟩
  · rw [modelA_ePT2, modelB_ePT2]
  · norm_num

end Internal
end SCI

namespace SCI
namespace Internal

/-- 【中文】`modelSingle` 在阈值 $2$ 下确实有被拒绝的连通外部行列式（其
$|\Delta E^{(2)}|=4/3\le2$），因此主定理 `rejected_residual_abs_sum_le` 不是空陈述。
[English] At threshold $2$, `modelSingle` indeed has a rejected connected external
determinant (its $|\Delta E^{(2)}|=4/3\le2$), so the main theorem
`rejected_residual_abs_sum_le` is not vacuous. -/
theorem modelSingle_rejected_nonempty :
    (modelSingle.toEN.rejectedConnDet 2).Nonempty := by
  refine ⟨(), ?_⟩
  simp [EpsteinNesbetModel.rejectedConnDet, EpsteinNesbetModel.connectedDet,
    EpsteinNesbetModel.connected, EpsteinNesbetModel.accepts,
    EpsteinNesbetModel.deltaE2, FullCIModel.toEN, modelSingle]
  norm_num

/-- 【中文】`modelSingle` 在阈值 $2$ 下被拒绝部分的二阶贡献之和为 $4/3$，而主定理
给出的界为 $2\cdot1=2$，界成立且非空。
[English] At threshold $2$, the total second-order contribution of the rejected part of
`modelSingle` is $4/3$, while the main theorem's bound is $2\cdot1=2$; the bound holds
and is non-vacuous. -/
theorem modelSingle_rejected_sum :
    (∑ I ∈ modelSingle.toEN.rejectedConnDet 2, modelSingle.toEN.deltaE2 I) = 4 / 3 := by
  rw [EpsteinNesbetModel.rejectedConnDet, modelSingle_connectedDet]
  rw [show (Finset.univ.filter (fun I => ¬ modelSingle.toEN.accepts 2 I)) = Finset.univ from by
    apply Finset.filter_true_of_mem
    intro I _
    simp [EpsteinNesbetModel.accepts, EpsteinNesbetModel.deltaE2, FullCIModel.toEN, modelSingle]
    norm_num]
  simp [EpsteinNesbetModel.deltaE2, FullCIModel.toEN, modelSingle]
  norm_num

/-- 【中文】`modelSingle` 的参考子空间（外部分量为零）的变分能量为 $0$。
[English] The variational energy of the reference subspace (vanishing external
component) of `modelSingle` is $0$. -/
theorem modelSingle_reference_ground :
    IsGroundEnergyOn (FullCIModel.quadForm modelSingle) FullCIModel.dot
      {x | x (Sum.inr ()) = 0} 0 := by
  constructor
  · intro x hx _
    rw [quadForm_modelSingle, hx]
    ring_nf
    simp
  · refine ⟨vecSingleRef, ?_, ?_, ?_⟩
    · simp [vecSingleRef]
    · intro h
      have h1 := congrFun h (Sum.inl ())
      norm_num [vecSingleRef] at h1
    · simp [quadForm_modelSingle, vecSingleRef]

/-- 【中文】`modelSingle` 展示变分上界是严格的：全空间基态能量为 $-4$，参考子空间的
变分能量为 $0$，故 $-4<0$。这验证 `variational_selected_subspace_ge_ground` 的
不等式不是恒等式。
[English] `modelSingle` exhibits a strict variational upper bound: the full-space
ground-state energy is $-4$ while the reference-subspace variational energy is $0$,
so $-4<0$. This verifies that the inequality in
`variational_selected_subspace_ge_ground` is not an identity. -/
theorem modelSingle_variational_strict :
    ∃ E_full E_ref : ℝ,
      IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot E_full ∧
      IsGroundEnergyOn (FullCIModel.quadForm modelSingle) FullCIModel.dot
        {x | x (Sum.inr ()) = 0} E_ref ∧
      E_full < E_ref := by
  exact ⟨-4, 0, modelSingle_ground, modelSingle_reference_ground, by norm_num⟩

end Internal
end SCI

/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs.lean — 证明模块汇总 / aggregator of the proof modules

  【中文】本模块汇总：
  * `Proofs.Core` — 选择准则的代数性质、二阶尾项界与 $E_{\mathrm{PT2}}$ 分解；
  * `Proofs.Variational` — Rayleigh 商变分上界、扩大空间单调性与有限维基态本征值；
  * `Proofs.Examples` — 三个具体矩阵模型的精确基态能量与两个反例。

  【English】This module aggregates:
  * `Proofs.Core`: algebraic properties of the selection rule, the second-order tail
    bound, and the decomposition of $E_{\mathrm{PT2}}$;
  * `Proofs.Variational`: the Rayleigh-quotient variational upper bound, monotonicity
    under enlargement, and the finite-dimensional ground-state eigenvalue;
  * `Proofs.Examples`: exact ground-state energies of three concrete matrix models and
    two counterexamples.
-/

/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块逐条对应 Theory Card 的公开陈述：
  1. Epstein–Nesbet 二阶能量贡献
     $\Delta E_I^{(2)}=\sum_{P}|\langle D_I|H|P\rangle|^2/(E_P-H_{II})$ 的定义与
     阈值选择准则（`deltaE2`、`accepts`、`accepts_iff`、`not_accepts_iff`、
     `accepts_mono`）；
  2. 二阶贡献的符号由分母符号决定（`deltaE2_nonpos_of_diag_gt`、
     `deltaE2_nonneg_of_diag_lt`）；
  3. 被拒绝行列式的剩余二阶尾项满足
     $|\sum_{\mathrm{rejected}}\Delta E_I^{(2)}|\le\theta\,|\mathrm{rejected}|$
     （主定理 `rejected_residual_abs_sum_le`）；
  4. 外部二阶估计 $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$
     的分解（`ePT2_split`）；
  5. 所选子空间的变分能量是全 CI 基态能量的上界
     （`variational_selected_subspace_ge_ground`），扩大空间只会降低变分能量
     （`variational_enlargement_le`），有限维下该 Rayleigh 商下确界就是基态本征值
     （`variational_ground_is_eigenvalue`），且参考子空间包含于所选扩大空间
     （`referenceSubspace_le_selectedSubspace`）；
  6. 二阶估计不是严格误差界（`ePT2_not_a_bound`），并且省略了外部行列式之间的
     耦合（`ePT2_omits_external_coupling`）。

  【English】This module mirrors the public statements of the Theory Card clause by
  clause:
  1. the definition of the Epstein–Nesbet second-order energy contribution
     $\Delta E_I^{(2)}=\sum_{P}|\langle D_I|H|P\rangle|^2/(E_P-H_{II})$ and the
     threshold selection rule (`deltaE2`, `accepts`, `accepts_iff`,
     `not_accepts_iff`, `accepts_mono`);
  2. the sign of the second-order contribution is determined by the signs of the
     denominators (`deltaE2_nonpos_of_diag_gt`, `deltaE2_nonneg_of_diag_lt`);
  3. the residual second-order tail of rejected determinants satisfies
     $|\sum_{\mathrm{rejected}}\Delta E_I^{(2)}|\le\theta\,|\mathrm{rejected}|$
     (main theorem `rejected_residual_abs_sum_le`);
  4. the decomposition of the external second-order estimate
     $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$ (`ePT2_split`);
  5. the variational energy of the selected subspace is an upper bound to the full-CI
     ground-state energy (`variational_selected_subspace_ge_ground`); enlarging the
     space can only lower the variational energy (`variational_enlargement_le`); in
     finite dimension the Rayleigh-quotient infimum is the ground-state eigenvalue
     (`variational_ground_is_eigenvalue`); and the reference subspace is contained in
     the selected enlarged subspace (`referenceSubspace_le_selectedSubspace`);
  6. the second-order estimate is not a strict error bound (`ePT2_not_a_bound`) and
     omits the couplings among external determinants
     (`ePT2_omits_external_coupling`).
-/

open scoped BigOperators
open Classical

namespace SCI

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

/-- 【中文】**选择准则的刻画**：阈值 `θ` 接受外部行列式 `I` 当且仅当
$|\Delta E_I^{(2)}|>\theta$。
[English] **Characterization of the selection rule**: threshold `θ` accepts the
external determinant `I` iff $|\Delta E_I^{(2)}|>\theta$. -/
theorem accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    M.accepts θ I ↔ θ < |M.deltaE2 I| :=
  Internal.accepts_iff M θ I

/-- 【中文】**被拒绝的刻画**：`I` 未被接受当且仅当
$|\Delta E_I^{(2)}|\le\theta$。
[English] **Characterization of rejection**: `I` is not accepted iff
$|\Delta E_I^{(2)}|\le\theta$. -/
theorem not_accepts_iff (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) (I : Ext) :
    ¬ M.accepts θ I ↔ |M.deltaE2 I| ≤ θ :=
  Internal.not_accepts_iff M θ I

/-- 【中文】**选择准则的单调性**：若 `θ₁ ≤ θ₂`，则被 `θ₂` 接受的每个行列式也被
`θ₁` 接受。
[English] **Monotonicity of the selection rule**: if `θ₁ ≤ θ₂`, every determinant
accepted at `θ₂` is also accepted at `θ₁`. -/
theorem accepts_mono (M : EpsteinNesbetModel Ref Ext) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (I : Ext) (hacc : M.accepts θ₂ I) : M.accepts θ₁ I :=
  Internal.accepts_mono M h I hacc

/-- 【中文】**负号情形**：若所有参考能量都低于外部对角元，则二阶贡献非正：
$\Delta E_I^{(2)}\le0$。
[English] **Negative-denominator case**: if every reference energy lies below the
external diagonal element, the second-order contribution is nonpositive:
$\Delta E_I^{(2)}\le0$. -/
theorem deltaE2_nonpos_of_diag_gt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.refEnergy P < M.diag I) : M.deltaE2 I ≤ 0 :=
  Internal.deltaE2_nonpos_of_diag_gt M I h

/-- 【中文】**正号情形**：若每个参考能量都高于外部对角元，则二阶贡献非负：
$0\le\Delta E_I^{(2)}$。
[English] **Positive-denominator case**: if every reference energy lies above the
external diagonal element, the second-order contribution is nonnegative:
$0\le\Delta E_I^{(2)}$. -/
theorem deltaE2_nonneg_of_diag_lt (M : EpsteinNesbetModel Ref Ext) (I : Ext)
    (h : ∀ P : Ref, M.diag I < M.refEnergy P) : 0 ≤ M.deltaE2 I :=
  Internal.deltaE2_nonneg_of_diag_lt M I h

/-- 【中文】**主定理：被拒绝行列式的剩余二阶尾项界**。设 `Ref`、`Ext` 为有限类型，
`M` 是满足所有分母非零的 Epstein–Nesbet 模型，`θ` 为选择阈值。则被拒绝的连通外部
行列式的二阶贡献之和满足
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$
这就是“同一公式估计剩余二阶误差”的定量内容：阈值直接控制未被选入变分空间的
二阶尾项总量。

[English] **Main theorem: residual second-order tail bound for rejected
determinants.** Let `Ref` and `Ext` be finite types, `M` an Epstein–Nesbet model with
all denominators nonzero, and `θ` the selection threshold. Then the sum of the
second-order contributions of rejected connected external determinants satisfies
$$\left|\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}\right|
  \le \theta\,|\mathrm{rejected}|.$$
This is the quantitative content of “the same formula estimates the residual
second-order error”: the threshold directly controls the total second-order tail that
is not included in the variational space. -/
theorem rejected_residual_abs_sum_le (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    |∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I| ≤ θ * (M.rejectedConnDet θ).card :=
  Internal.rejected_residual_abs_sum_le M θ

/-- 【中文】**外部二阶估计的分解**：
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$
[English] **Decomposition of the external second-order estimate**:
$$E_{\mathrm{PT2}}
  =\sum_{I\in\mathrm{selected}}\Delta E_I^{(2)}
   +\sum_{I\in\mathrm{rejected}}\Delta E_I^{(2)}.$$ -/
theorem ePT2_split (M : EpsteinNesbetModel Ref Ext) (θ : ℝ) :
    M.ePT2 = (∑ I ∈ M.selectedConnDet θ, M.deltaE2 I)
      + ∑ I ∈ M.rejectedConnDet θ, M.deltaE2 I :=
  Internal.ePT2_split M θ

/-- 【中文】**变分上界（Rayleigh–Ritz）**：设 `T` 是实内积空间上的连续线性算子，
`S` 是非平凡子空间。则全空间 Rayleigh 商的下确界不超过 `S` 上 Rayleigh 商的下确界：
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
在全 CI 语境中，左边是全 CI 基态能量，右边是所选子空间对角化得到的变分能量，
因此后者是前者的上界。

[English] **Variational upper bound (Rayleigh–Ritz)**: let `T` be a continuous linear
operator on a real inner product space and `S` a nontrivial subspace. Then the
infimum of the Rayleigh quotient over the full space is at most its infimum over
`S`:
$$\inf_{x\ne0}\frac{\langle x,Tx\rangle}{\|x\|^2}
  \le \inf_{0\ne x\in S}\frac{\langle x,Tx\rangle}{\|x\|^2}.$$
In the full-CI setting the left side is the full-CI ground-state energy and the right
side is the variational energy obtained by diagonalizing the selected subspace, so the
latter is an upper bound for the former. -/
theorem variational_selected_subspace_ge_ground
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (S : Submodule ℝ E) [Nontrivial E] [Nontrivial S] :
    (⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient (x : E))
      ≤ (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E)) :=
  Internal.variational_selected_subspace_ge_ground T S

/-- 【中文】**扩大空间的单调性**：若参考空间 `R` 包含于扩大空间 `S`，则
$E_S\le E_R$；加入被接受的行列式只会降低（或保持）变分能量。
[English] **Monotonicity under enlargement**: if the reference space `R` is contained
in the enlarged space `S`, then $E_S\le E_R$; adding accepted determinants can only
lower (or preserve) the variational energy. -/
theorem variational_enlargement_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (R S : Submodule ℝ E) (hRS : R ≤ S)
    [Nontrivial R] [Nontrivial S] :
    (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E))
      ≤ (⨅ x : {x : R // x ≠ 0}, T.rayleighQuotient ((x : R) : E)) :=
  Internal.variational_enlargement_le T R S hRS

/-- 【中文】**有限维基态本征值**：在有限维实内积空间中，对称 Hamiltonian 的
Rayleigh 商下确界确为本征值，即基态能量。
[English] **Finite-dimensional ground-state eigenvalue**: in a finite-dimensional real
inner product space, the infimum of the Rayleigh quotient of a symmetric Hamiltonian is
indeed an eigenvalue, i.e. the ground-state energy. -/
theorem variational_ground_is_eigenvalue
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    Module.End.HasEigenvalue T
      (⨅ x : {x : E // x ≠ 0},
        (inner ℝ (T (x : E)) (x : E) / ‖(x : E)‖ ^ 2 : ℝ)) :=
  Internal.variational_ground_is_eigenvalue T hT

/-- 【中文】**参考子空间的包含关系**：参考子空间包含于带选择准则的扩大子空间。
[English] **Inclusion of the reference subspace**: the reference subspace is contained
in the selection-rule enlarged subspace. -/
theorem referenceSubspace_le_selectedSubspace
    (M : FullCIModel Ref Ext) (θ : ℝ) :
    M.referenceSubspace ≤ M.selectedSubspace θ :=
  Internal.referenceSubspace_le_selectedSubspace M θ

/-- 【中文】**反例：二阶估计不是严格误差界**。存在一个模型，其外部二阶估计为
$+4/3$，而精确全 CI 基态能量为 $-4$。因此 $E_0+E_{\mathrm{PT2}}$ 不是全 CI 能量的
严格下界，也不能作为有保证的误差证书。
[English] **Counterexample: the second-order estimate is not a strict error bound.**
There exists a model whose external second-order estimate is $+4/3$ while the exact
full-CI ground-state energy is $-4$. Hence $E_0+E_{\mathrm{PT2}}$ is not a strict lower
bound for the full-CI energy and cannot serve as a guaranteed error certificate. -/
theorem ePT2_not_a_bound :
    ∃ (M : FullCIModel Unit Unit) (E_gs : ℝ),
      IsGroundEnergy (FullCIModel.quadForm M) FullCIModel.dot E_gs ∧
      FullCIModel.ePT2 M = 4 / 3 ∧ E_gs = -4 ∧ E_gs < FullCIModel.ePT2 M :=
  Internal.ePT2_not_a_bound

/-- 【中文】**反例：二阶估计省略外部–外部耦合**。存在两个外部–外部耦合不同、但
参考数据完全相同的模型，它们的 $E_{\mathrm{PT2}}$ 相同（$-2$），精确基态能量却不同
（$-1$ 与 $-3/2$）。这形式化了“二阶估计省略了所选外部行列式之间的耦合”。
[English] **Counterexample: the second-order estimate omits external–external
coupling.** There exist two models with different external–external couplings but
identical reference data whose $E_{\mathrm{PT2}}$ values coincide ($-2$) while their
exact ground-state energies differ ($-1$ and $-3/2$). This formalizes the statement
that the second-order estimate omits the couplings among selected external
determinants. -/
theorem ePT2_omits_external_coupling :
    ∃ (MA MB : FullCIModel Unit (Fin 2)) (EA EB : ℝ),
      FullCIModel.ePT2 MA = FullCIModel.ePT2 MB ∧
      IsGroundEnergy (FullCIModel.quadForm MA) FullCIModel.dot EA ∧
      IsGroundEnergy (FullCIModel.quadForm MB) FullCIModel.dot EB ∧
      EA ≠ EB :=
  Internal.ePT2_omits_external_coupling

/-- 【中文】**具体值检查**：`modelSingle` 的外部二阶估计为 $4/3$。
[English] **Concrete value check**: the external second-order estimate of
`modelSingle` is $4/3$. -/
theorem modelSingle_ePT2 : FullCIModel.ePT2 modelSingle = 4 / 3 :=
  Internal.modelSingle_ePT2

/-- 【中文】**具体值检查**：`modelA` 与 `modelB` 的外部二阶估计均为 $-2$。
[English] **Concrete value check**: the external second-order estimates of `modelA`
and `modelB` are both $-2$. -/
theorem modelA_modelB_ePT2 :
    FullCIModel.ePT2 modelA = -2 ∧ FullCIModel.ePT2 modelB = -2 :=
  ⟨Internal.modelA_ePT2, Internal.modelB_ePT2⟩

/-- 【中文】**具体值检查**：`modelA` 的精确基态能量为 $-1$。
[English] **Concrete value check**: the exact ground-state energy of `modelA` is
$-1$. -/
theorem modelA_ground :
    IsGroundEnergy (FullCIModel.quadForm modelA) FullCIModel.dot (-1) :=
  Internal.modelA_ground

/-- 【中文】**具体值检查**：`modelB` 的精确基态能量为 $-3/2$。
[English] **Concrete value check**: the exact ground-state energy of `modelB` is
$-3/2$. -/
theorem modelB_ground :
    IsGroundEnergy (FullCIModel.quadForm modelB) FullCIModel.dot (-3 / 2) :=
  Internal.modelB_ground

/-- 【中文】**具体值检查**：`modelSingle` 的精确基态能量为 $-4$。
[English] **Concrete value check**: the exact ground-state energy of `modelSingle` is
$-4$. -/
theorem modelSingle_ground :
    IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot (-4) :=
  Internal.modelSingle_ground


/-- 【中文】**非平凡性检查（主定理）**：`modelSingle` 在阈值 $2$ 下确有被拒绝的连通
外部行列式，因此 `rejected_residual_abs_sum_le` 不是空陈述。
[English] **Nontriviality check (main theorem)**: at threshold $2$, `modelSingle`
indeed has a rejected connected external determinant, so
`rejected_residual_abs_sum_le` is not vacuous. -/
theorem modelSingle_rejected_nonempty :
    (modelSingle.toEN.rejectedConnDet 2).Nonempty :=
  Internal.modelSingle_rejected_nonempty

/-- 【中文】**非平凡性检查（主定理的数值）**：`modelSingle` 在阈值 $2$ 下被拒绝部分的
二阶贡献之和为 $4/3$，而主定理的界为 $2\cdot1=2$。
[English] **Nontriviality check (numerical value of the main theorem)**: at
threshold $2$, the total second-order contribution of the rejected part of
`modelSingle` is $4/3$, while the main theorem's bound is $2\cdot1=2$. -/
theorem modelSingle_rejected_sum :
    (∑ I ∈ modelSingle.toEN.rejectedConnDet 2, modelSingle.toEN.deltaE2 I) = 4 / 3 :=
  Internal.modelSingle_rejected_sum

/-- 【中文】**非平凡性检查（变分上界）**：`modelSingle` 的全空间基态能量为 $-4$，
参考子空间的变分能量为 $0$，故变分上界是严格的（$-4<0$），不是恒等式。
[English] **Nontriviality check (variational upper bound)**: for `modelSingle` the
full-space ground-state energy is $-4$ and the reference-subspace variational energy
is $0$, so the variational upper bound is strict ($-4<0$), not an identity. -/
theorem modelSingle_variational_strict :
    ∃ E_full E_ref : ℝ,
      IsGroundEnergy (FullCIModel.quadForm modelSingle) FullCIModel.dot E_full ∧
      IsGroundEnergyOn (FullCIModel.quadForm modelSingle) FullCIModel.dot
        {x | x (Sum.inr ()) = 0} E_ref ∧
      E_full < E_ref :=
  Internal.modelSingle_variational_strict

end SCI

/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Theory.lean — 形式化工件的根模块 / root module of the formalization artifact

  【中文】选择性 CI 用二阶能量贡献决定哪些外部行列式进入变分空间。设参考行列式
  空间 $\mathcal P$ 的 Hamiltonian 本征态为 $|P\rangle$、能量为 $E_P$，外部行列式
  $|D_I\rangle$ 的对角元为 $H_{II}$。Epstein–Nesbet 分解下的二阶贡献为
  $$\Delta E_I^{(2)}=\sum_{P\in\mathcal P}
      \frac{|\langle D_I|\hat H|P\rangle|^2}{E_P-H_{II}},$$
  前提是所有分母非零且参考空间 Hamiltonian 已对角化。选择准则接受
  $|\Delta E_I^{(2)}|$ 超过阈值 $\theta$ 的行列式，并在扩大空间中重新对角化。
  得到变分参考波函数 $\Psi_0$（能量 $E_0$）后，同一公式给出外部二阶估计
  $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$（只计入与参考空间
  连通的行列式）。

  本工件严格区分两类结论：
  * **变分上界**：所选子空间的变分能量始终不低于全 CI 基态能量
    （`variational_selected_subspace_ge_ground`）；
  * **微扰估计**：$E_{\mathrm{PT2}}$ 只是估计，不是严格误差界；它省略高阶项和
    外部行列式之间的耦合（`ePT2_not_a_bound`、`ePT2_omits_external_coupling`）。
  此外，主定理 `rejected_residual_abs_sum_le` 给出被阈值拒绝的剩余二阶尾项的
  定量界：其绝对值不超过 $\theta$ 乘以被拒绝行列式的个数。

  模块布局：
  * `Definitions` — `EpsteinNesbetModel`、`deltaE2`、`connected`、`accepts`、
    `selectedConnDet` / `rejectedConnDet`、`ePT2`、`ePT2Total`、`FullCIModel`、
    `quadForm`、`dot`、`referenceSubspace`、`selectedSubspace`、`IsGroundEnergy`，
    以及具体模型 `modelSingle` / `modelA` / `modelB`；
  * `Proofs.Core` — 选择准则代数、二阶尾项界 `rejected_residual_abs_sum_le`、
    `ePT2_split`；
  * `Proofs.Variational` — Rayleigh 商变分上界、扩大空间单调性、有限维基态本征值；
  * `Proofs.Examples` — 三个具体矩阵模型的精确基态能量（SOS 证书）与两个反例；
  * `Proofs` — 证明模块汇总；
  * `Statements` — 面向关系分析的公开定理层。

  【English】Selected CI uses second-order energy contributions to decide which
  external determinants enter the variational space. Let the reference determinant
  space $\mathcal P$ have Hamiltonian eigenstates $|P\rangle$ with energies $E_P$,
  and let the external determinant $|D_I\rangle$ have diagonal element $H_{II}$.
  Under the Epstein–Nesbet decomposition the second-order contribution is
  $$\Delta E_I^{(2)}=\sum_{P\in\mathcal P}
      \frac{|\langle D_I|\hat H|P\rangle|^2}{E_P-H_{II}},$$
  provided every denominator is nonzero and the reference-space Hamiltonian is
  diagonalized. The selection rule accepts determinants whose
  $|\Delta E_I^{(2)}|$ exceeds a threshold $\theta$, and the Hamiltonian is
  re-diagonalized in the enlarged space. After obtaining a variational reference
  wavefunction $\Psi_0$ with energy $E_0$, the same formula gives the external
  second-order estimate
  $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$ (only determinants
  connected to the reference space are included).

  This artifact separates two kinds of conclusions:
  * **variational upper bound**: the variational energy of the selected subspace is
    always at least the full-CI ground-state energy
    (`variational_selected_subspace_ge_ground`);
  * **perturbative estimate**: $E_{\mathrm{PT2}}$ is only an estimate, not a strict
    error bound; it omits higher-order terms and the couplings among external
    determinants (`ePT2_not_a_bound`, `ePT2_omits_external_coupling`).
  In addition, the main theorem `rejected_residual_abs_sum_le` gives a quantitative
  bound on the residual second-order tail rejected by the threshold: its absolute
  value is at most $\theta$ times the number of rejected determinants.

  Module layout:
  * `Definitions` — `EpsteinNesbetModel`, `deltaE2`, `connected`, `accepts`,
    `selectedConnDet` / `rejectedConnDet`, `ePT2`, `ePT2Total`, `FullCIModel`,
    `quadForm`, `dot`, `referenceSubspace`, `selectedSubspace`, `IsGroundEnergy`,
    and the concrete models `modelSingle` / `modelA` / `modelB`;
  * `Proofs.Core` — selection-rule algebra, the second-order tail bound
    `rejected_residual_abs_sum_le`, and `ePT2_split`;
  * `Proofs.Variational` — Rayleigh-quotient variational upper bound, monotonicity
    under enlargement, and the finite-dimensional ground-state eigenvalue;
  * `Proofs.Examples` — exact ground-state energies of three concrete matrix models
    (SOS certificates) and two counterexamples;
  * `Proofs` — aggregator of the proof modules;
  * `Statements` — public theorem layer for relation analysis.
-/
