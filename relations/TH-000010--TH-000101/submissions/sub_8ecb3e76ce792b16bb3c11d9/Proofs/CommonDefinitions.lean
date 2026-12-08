/-
# Bridge layer: candidate space, symbol mapping and bridge premises / 桥接层

【中文】本模块定义关系分析所需的候选空间、符号映射与桥前提。左侧 TH-000010（RACI，本模块命名空间 `LeftInterface`）是只含辐射/非辐射
双通道的动力学–产额模型，参数为 $(k_r, A_{nr}, k_B, T, B_{\mathrm{access}})$；右侧 TH-000101（KKR，本模块命名空间 `RightInterface`）是
因果线性光学响应模型，参数为实频处复极化率 $\chi=\chi' + i\chi''$。两者的接口里没有可直接对齐的量：
RACI 没有频率、没有复极化率、没有主值积分；KKR 没有速率常数、没有温度、没有势垒。科学经验链接
（例如 "$k_{nr}$ 来自 $\chi''$ 在锥形交叉附近的线宽"）在 RACI 卡片中被显式排除为“未做微观推导”
（卡片假设 A3 直接把 Arrhenius 形式作为定义给出），在 KKR 卡片中也不存在。因此诚实的候选空间是：

* 候选 A（桥接蕴含）：假设一个桥前提把 KKR 的对象解码为 RACI 的参数（或反之），在该桥下检验
  能否证明一侧主定理蕴含另一侧主定理；
* 候选 B（共享编码的极限退化）：两侧是否可以共享同一个参数函数（例如把非辐射速率前因子解码为
  $\chi''$ 的取值），从而在一个共享编码里把一侧陈述写成另一侧的退化情形；
* 候选 C（观测等价/可区分性）：两侧是否对同一可观测（如聚集相“更亮”）给出相同的判据；
* 候选 D（数学巧合）：两侧都使用 $\exp$、$2/\pi$ 等常数，是否构成数学巧合。

本模块把候选 A–C 的桥前提写成显式 Lean 定义（`ChemRelation.BridgePremise`），并对候选 B 给出
**否定结论**（`ChemRelation.kkr_channel_independent`，见 `Proofs/Statements.lean`）：仿射解码 $k_{nr} = a\cdot\chi'' + b$
在 $k_B=T=1$ 时只依赖 $(A_{nr},B)$ 而与任何 $\chi''$ 无关，而给定 $\chi''$ 的半线主值唯一（右侧
`KKR.dispersion_determined_by_absorption` 的语义是 $\chi'$ 由 $\chi''$ 决定，$\chi''$ 本身不受约束）。
因此仿射共享编码 $k_{nr}=a\chi''+b$ 还必须额外规定 $(A_{nr},B,k_B,T)$ 与 $\chi''$ 的对应关系，而两侧接口
都不提供这种对应——桥前提 B2 因此未被证立（见 `Proofs/Statements.lean` 的
`ChemRelation.kkr_channel_independent`）。

英文说明见各定义上方的双语注释块。
-/
import Proofs.CommonInterface

/-!
[English] This module defines the candidate space, the symbol mapping and the bridge premises of the
relation analysis. The left theory TH-000010 (RACI) is a two-channel kinetic/yield model with parameters
$(k_r, A_{nr}, k_B, T, B_{\mathrm{access}})$; the right theory TH-000101 (KKR) is a causal linear optical
response model with parameters being the complex susceptibility $\chi = \chi' + i\chi''$ on real frequencies.
Neither interface contains a symbol that can be aligned with the other: RACI has no frequency, no complex
susceptibility and no principal value, while KKR has no rate constant, no temperature and no barrier face.
The empirical link ("$k_{nr}$ comes from the $\chi''$ linewidth near a conical intersection") is explicitly
excluded by the RACI card, which takes the Arrhenius form as a *definition* (assumption A3) and states that no
microscopic derivation is requested; the KKR card contains no such link either. Hence the candidate space is:

* Candidate A (bridged implication): a bridge premise decodes the KKR object into RACI parameters (or vice
  versa), and one checks whether one side's primary theorem implies the other's;
* Candidate B (shared-encoding degeneration): both sides could share one parameter function (for instance
  decoding the RACI prefactor as the value of $\chi''$), so that one statement becomes a degeneration of the
  other under a shared encoding;
* Candidate C (observational equivalence / distinguishability): whether both sides give the same criterion
  for the same observable (e.g. "the aggregate is brighter");
* Candidate D (mathematical coincidence): both use $\exp$, $2/\pi$ etc., whether that is a coincidence.

This module states the bridge premises of candidates A–C as explicit Lean definitions
(`ChemRelation.BridgePremise`) and proves a **negative result for candidate B**:
`Proofs/Statements.lean` (`ChemRelation.kkr_channel_independent`) shows that the RACI rate kernel at
$k_B=T=1$ depends only on $(A_{nr},B)$ and on no $\chi''$, while the half-line principal value of a given
$\chi''$ is unique (the right artifact's `KKR.dispersion_determined_by_absorption` says that $\chi'$
is determined by $\chi''$, and $\chi''$ itself is not constrained). Hence an affine shared encoding
$k_{nr}=a\chi''+b$ must additionally prescribe how $(A_{nr},B,k_B,T)$ corresponds to $\chi''$, and neither
interface supplies such a prescription — bridge premise B2 stays unjustified.
-/

namespace ChemRelation

open RACI KKR

/--
【中文】桥前提的单字段记录：`Prop` 型陈述加上其来源标签。桥前提在本工件中从不作为公理引入，只作为
定理的显式假设被使用（`source` 取 `"card"` / `"gap"` / `"literature-missing"`）。

[English] Single-field record for a bridge premise: a `Prop`-valued statement together with its source tag.
Bridge premises are never introduced as axioms here; they are only used as explicit hypotheses of theorems
(`source` is one of `"card"`, `"gap"`, `"literature-missing"`).
-/
structure BridgePremise where
  statement : Prop
  source : String

/--
【中文】**候选 A 的桥前提（B1）**：一个解码把 RACI 参数组映射到复极化率族，使得溶液相与聚集相之间的
可达势垒比较可以写成 KKR 侧某个实频数据的不等式。该映射在两张卡片中都不存在；本工件只把它当作
显式假设 `b1` 使用，并证明：即便给定 `b1`，单靠 KKR 主定理也不能推出 RACI 主定理，因为 RACI 结论还
需要 $k_r>0$、$A_{nr}>0$、$T>0$（`RACI.hypothesis_Anr_pos_essential`、
`RACI.hypothesis_T_pos_essential`），而 KKR 结构 `KKR.CausalAnalyticData` 对这些正性一无所知。

[English] **Bridge premise of candidate A (B1)**: a decoding maps a RACI parameter group to a family of
complex susceptibilities so that the access-barrier comparison between the solution and the aggregate state
can be written as an inequality of real-frequency KKR data. This map does not exist in either card; the
artifact only uses it as the explicit hypothesis `b1`, and it proves that even with `b1` the KKR primary
theorem alone cannot yield the RACI primary theorem, because the RACI conclusion also needs
$k_r>0$, $A_{nr}>0$ and $T>0$ (`RACI.hypothesis_Anr_pos_essential`, `RACI.hypothesis_T_pos_essential`)
while the KKR structure `KKR.CausalAnalyticData` says nothing about any positivity.
-/
def decodeBarrierToSusceptibility : BridgePremise :=
  { statement :=
      ∀ (χ : KKR.Susceptibility) (Bsol Bagg : ℝ),
        Bsol < Bagg →
          χ.chi_im Bsol ≤ χ.chi_im Bagg ∨ χ.chi_im Bagg ≤ χ.chi_im Bsol,
    source := "literature-missing" }

/--
【中文】参考频率 $\omega_0 = 0$：把缓冲探针的读数固定在一个参考点上。它不进入任何一侧的卡片，只用于
让下面的解码定义有意义。

[English] Reference frequency $\omega_0 = 0$: a fixed reference point for the probe reading. It appears in
neither card and only makes the decoding below well formed.
-/
def ω0 : ℝ := 0

/--
【中文】**候选 B 的桥前提（B2）**：共享编码把 RACI 的非辐射速率解码为复极化率的虚部，
$k_{nr} = a\cdot\chi'' + b$（$a,b\in\mathbb{R}$ 固定）。这是把两条卡片放到同一解码下所需的最窄假设；
本工件指出该桥必须额外规定 $(A_{nr},B,k_B,T)$ 与 $\chi''$ 的对应（见 `ChemRelation.kkr_channel_independent`）。

[English] **Bridge premise of candidate B (B2)**: a shared encoding decodes the RACI nonradiative rate as the
imaginary part of the susceptibility, $k_{nr} = a\cdot\chi'' + b$ with fixed reals $a, b$. This is the
narrowest assumption needed to place both cards under one decoding; the artifact proves a negative result
of this class requires an extra prescription of how $(A_{nr},B,k_B,T)$ corresponds to $\chi''$ (see
`ChemRelation.kkr_channel_independent`).
-/
def affineKnrOfAbsorption (a b : ℝ) : BridgePremise :=
  { statement :=
      ∀ (χ : KKR.Susceptibility) (Anr B kB T : ℝ),
        RACI.nonradiativeRate Anr B kB T = a * χ.chi_im ω0 + b,
    source := "literature-missing" }

/--
【中文】**候选 C 的桥前提（B3）**：可观测对齐——把 RACI 的“聚集相更亮”判据与 KKR 的“$\chi'$ 与 $\chi''$
之间的因果约束”看作同一可观测的两个描述。两张卡片都没有给出这种对齐；本工件把它记为未被证立的桥前提。

[English] **Bridge premise of candidate C (B3)**: observable alignment — the RACI criterion "the aggregate is
brighter" and the KKR causal constraint between $\chi'$ and $\chi''$ describe the same observable. Neither card
supplies such an alignment; the artifact records it as an unjustified bridge premise.
-/
def observableAlignment : BridgePremise :=
  { statement :=
      ∀ (χ : KKR.Susceptibility) (M : RACI.SharedParams) (B : ℝ),
        RACI.SharedParams.yieldAt M B = χ.chi_re (M.Anr * B),
    source := "literature-missing" }

/--
【中文】符号映射（定义层，只支持定义层面的关系）：把 RACI 的非辐射速率公式写成 KKR 侧可读的形式，
即速率是“指数核”而非“主值积分核”。该映射是**纯定义的**，按纪律不能单独支撑实质等价。

[English] Symbol mapping (definitional layer only, which by the discipline cannot alone support a substantive
equivalence): the RACI rate formula rewritten in a KKR-readable shape, i.e. a rate is an "exponential kernel"
rather than a "principal-value integral kernel".
-/
def expKernelVsPVKernel : Prop :=
  (∀ Anr B kB T : ℝ,
      RACI.nonradiativeRate Anr B kB T = Anr * Real.exp (-(B / (kB * T)))) ∧
    (∀ (χ : KKR.Susceptibility) (ω : ℝ),
        KKR.CardEvenRelation χ →
          ∃ v : ℂ, KKR.PVEven χ.chi_im ω v ∧ (χ.chi_re ω : ℂ) = (2 / (Real.pi : ℂ)) * v)

namespace BridgePremise

/--
【中文】把桥前提作为显式假设转成 Lean 假设（`b.holds` 是 `b.statement` 的别称，便于在定理里阅读）。

[English] Turns a bridge premise into an explicit Lean hypothesis (`b.holds` is an alias of `b.statement`,
for readability inside theorems).
-/
def holds (b : BridgePremise) : Prop := b.statement

end BridgePremise

end ChemRelation
