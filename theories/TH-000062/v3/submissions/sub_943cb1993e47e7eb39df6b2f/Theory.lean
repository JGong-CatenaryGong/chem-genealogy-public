/-
  Theory TH-000062 — MPA（Mulliken 布居分析 / Mulliken Population Analysis）
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): For real LCAO coefficients, orbital occupation numbers n_i, and
  overlap S_{μν}, define the gross population of basis function μ by
  N_μ = ∑_i n_i [c_{μi}² + ∑_{ν≠μ} c_{μi} c_{νi} S_{μν}]. The gross population of atom A is
  N_A = ∑_{μ∈A} N_μ = ∑_{μ∈A} (PS)_{μμ} for a consistently defined density matrix, and its net
  charge is Q_A = Z_A - N_A when all electrons are represented. Normalization implies
  ∑_μ N_μ = ∑_A N_A = N and hence ∑_A Q_A = ∑_A Z_A - N. These are algebraic conservation
  identities of the Mulliken convention, not proof that atomic charges are unique observables.

  理论卡（statement_zh）：对实 LCAO 系数、轨道占据数 n_i 与重叠 S_{μν}，基函数 μ 的总布居定义为
  N_μ = ∑_i n_i [c_{μi}² + ∑_{ν≠μ} c_{μi} c_{νi} S_{μν}]。原子 A 的总布居为
  N_A = ∑_{μ∈A} N_μ = ∑_{μ∈A} (PS)_{μμ}（密度矩阵约定须一致）；全电子表示下其净电荷为
  Q_A = Z_A - N_A。轨道归一化给出 ∑_μ N_μ = ∑_A N_A = N，从而 ∑_A Q_A = ∑_A Z_A - N。
  这些是 Mulliken 约定的代数守恒恒等式，并不证明原子电荷是唯一可观测量。

  Module layout / 模块布局：
  * `Definitions` — `PopulationModel`（实系数、占据数、重叠矩阵、原子归属、核电荷以及重叠对称性、
    基函数归一化、轨道归一化、占据数非负性）与密度矩阵、Mulliken 对角元、基函数/原子总布居、
    净电荷、电子数等定义。
  * `Proofs.Basic` — 卡片式基函数布居等于 $(PS)_{\mu\mu}$；总布居等于电子数。
  * `Proofs.Conservation` — 原子划分求和、净电荷守恒、主定理 `PopulationModel.mullikenConservation`
    与解包定理 `mullikenConservationExplicit`。
  * `Proofs.Checks` — 两基函数、两原子、单轨道的具体模型（非空性/非平凡性检查）。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 公开陈述层：主定理与各守恒结论的卡片对应接口。

  Scope notes / 范围说明：
  * 卡片明确声明这些恒等式“不证明原子电荷是唯一可观测量”，也指出 Mulliken 划分依赖基组。
    本工件只形式化卡片给出的代数恒等式；基组依赖性与“非可观测量”是卡片自身的限定性说明，
    不作为 Lean 定理陈述，也不声称任何唯一性/不变性。
  * 重叠矩阵对称性、基函数归一化 $S_{\mu\mu}=1$、轨道归一化与原子归属是卡片公式隐含的约定，
    均在 `PopulationModel` 中作为显式字段给出，并在 report 的 `premise_gaps` 中逐项说明。
  * 不引入任何 kernel 模块；人口分析概念不在当前 kernel 中，使用本地 provisional 定义。

  【English】Scope notes:
  * The card explicitly says these identities do "not proof that atomic charges are unique
    observables" and notes that the Mulliken partition is basis-set dependent. This artifact
    formalizes only the card's algebraic identities; basis-set dependence and non-observability
    are the card's own limiting remarks, not Lean theorems, and no uniqueness or invariance is
    claimed.
  * Overlap symmetry, normalized basis functions ($S_{\mu\mu}=1$), orbital normalization, and the
    atom assignment are conventions implicit in the card's formula; all are explicit fields of
    `PopulationModel` and are itemized in the report's `premise_gaps`.
  * No kernel module is imported; population-analysis concepts are not in the current kernel, so
    local provisional definitions are used.
-/
import Statements
