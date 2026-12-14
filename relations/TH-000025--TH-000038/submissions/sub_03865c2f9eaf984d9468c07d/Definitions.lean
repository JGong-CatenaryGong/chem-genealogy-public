/-
  ChemRelation — bridge definitions for the relation between
  TH-000025 "Einstein A/B Coefficient Detailed-Balance Relation"
  (Einstein 系数细平衡关系) v3
  and
  TH-000038 "Stern–Volmer Quenching" (Stern–Volmer 猝灭理论) v3.

  The relation is a CONDITIONAL COMPOSITION.  The left endpoint fixes the
  degeneracy-weighted detailed-balance identity $g_1 B_{12}=g_2 B_{21}$ between
  the Einstein absorption and stimulated-emission coefficients of a two-level
  transition.  The right endpoint fixes the Stern–Volmer law
  $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$ for purely dynamic quenching of a single
  fluorophore population, with $K_{SV}=k_q/k_0$.  The two cards share no
  quantity: neither mentions the other's coefficients, and neither implies the
  other.  They become composable only if the fluorophore's *upper level* is the
  left card's level 2, its *intrinsic (unquenched) decay is purely radiative*,
  and its spontaneous rate $A_{21}$ is tied to the stimulated-emission
  coefficient $B_{21}$ by the Einstein A/B relation $A_{21}=C\,B_{21}$ with a
  positive conversion factor $C$ (standard value $C=8\pi h\nu^3/c^3$ in the
  radiation convention of the left card; the numerical value depends on the
  convention, e.g. a $2\pi$ factor for angular-frequency spectral densities).

  Those identifications are bridge premises, NOT consequences of either
  accepted interface.  They are explicit fields of `ChemRelation.bridgePremise`
  and are registered in `bridge_premises` and `premise_gaps` of `report.json`.
  In particular the left artifact deliberately introduces neither $A_{21}$ nor
  a kinetic model, and the right artifact deliberately introduces no Einstein
  coefficient, so the bridge is load-bearing: without it there is no relation.

  【中文】本关系是条件组合。左端固定两能级跃迁的爱因斯坦吸收系数与受激发射
  系数之间的带简并度权重细平衡恒等式 $g_1 B_{12}=g_2 B_{21}$；右端固定单一
  荧光团群体纯动态猝灭的 Stern–Volmer 定律
  $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$，$K_{SV}=k_q/k_0$。两张卡片没有共享的
  物理量：任一方都不提及对方的系数，也不蕴含对方。只有当荧光团上能级就是左端
  的能级 2、其未猝灭的本征衰变是纯辐射的、且自发辐射速率 $A_{21}$ 与受激发射
  系数 $B_{21}$ 由爱因斯坦 A/B 关系 $A_{21}=C\,B_{21}$（正的转换因子 $C$，
  在左端辐射约定下标准值为 $C=8\pi h\nu^3/c^3$；若以角频率谱密度表述则相差
  $2\pi$）联系时，两端才可组合。这些都是桥前提，不是任一已接受接口的推论；
  它们是 `ChemRelation.bridgePremise` 的显式字段，并登记在 `report.json` 的
  `bridge_premises` 与 `premise_gaps` 中。特别地，左端工件明确不引入
  $A_{21}$ 或动力学模型，右端工件明确不引入爱因斯坦系数，因此桥是承重的：
  没有它就没有关系。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ChemRelation

open Einstein SternVolmer

/-! ## Bridge-side symbols / 桥侧符号 -/

/-- 【中文】上能级的总本征衰变速率：辐射速率 $A_{21}$ 与非辐射速率 `knr`
之和，$k_0=A_{21}+k_{nr}$。右端卡片的 `k0` 按此解码。
[English] Total intrinsic decay rate of the upper level: the radiative rate
$A_{21}$ plus the nonradiative rate `knr`, $k_0=A_{21}+k_{nr}$.  This is the
decoding of the right endpoint's `k0`. -/
def intrinsicDecayRate (A21 knr : ℝ) : ℝ := A21 + knr

/-- 【中文】桥侧辐射速率：由左端受激发射系数经爱因斯坦 A/B 因子得到的自发
辐射速率 $C\,B_{21}$。
[English] Bridge-side radiative rate: the spontaneous rate obtained from the
left endpoint's stimulated-emission coefficient through the Einstein A/B factor,
$C\,B_{21}$. -/
noncomputable def radiativeRate (C B21 : ℝ) : ℝ := C * B21

/-- 【中文】桥侧 Stern–Volmer 常数：把桥侧总本征速率 `intrinsicDecayRate`
送入右端 `SternVolmer.sternVolmerConstant`，即 $K_{SV}=k_q/(A_{21}+k_{nr})$。
[English] Bridge-side Stern–Volmer constant: the right endpoint's
`SternVolmer.sternVolmerConstant` fed with the bridge-side total intrinsic rate,
$K_{SV}=k_q/(A_{21}+k_{nr})$. -/
noncomputable def bridgedSternVolmerConstant (A21 knr kq : ℝ) : ℝ :=
  SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq

/-- 【中文】桥侧强度比：把桥侧总本征速率送入右端 `sternVolmerRatio`，即卡片
的模型比值 $I_0/I=(k_0+k_q q)/k_0$ 在 $k_0=A_{21}+k_{nr}$ 处的取值。
[English] Bridge-side intensity ratio: the right endpoint's `sternVolmerRatio`
fed with the bridge-side total intrinsic rate, i.e. the card's model ratio
$I_0/I=(k_0+k_q q)/k_0$ at $k_0=A_{21}+k_{nr}$. -/
noncomputable def bridgedRatio (A21 knr kq q : ℝ) : ℝ :=
  SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q

/-- 【中文】吸收路线斜率：用左端卡片的辅助吸收系数
`Einstein.TwoLevelEinstein.absorptionCoefficient` $=(g_2/g_1)B_{21}$ 写出的
Stern–Volmer 斜率 $(g_2/g_1)\,k_q/(C\,B_{\mathrm{abs}})$。在纯辐射桥下它恒等于
$k_q/(C B_{21})$（`ChemRelation.slope_eq_absorptionRouteSlope`），无需细平衡。
[English] Absorption-route slope: the Stern–Volmer slope written with the left
card's auxiliary absorption coefficient
`Einstein.TwoLevelEinstein.absorptionCoefficient` $=(g_2/g_1)B_{21}$, namely
$(g_2/g_1)\,k_q/(C\,B_{\mathrm{abs}})$.  Under the purely radiative bridge it
equals $k_q/(C B_{21})$ identically
(`ChemRelation.slope_eq_absorptionRouteSlope`), without detailed balance. -/
noncomputable def absorptionRouteSlope (E : Einstein.TwoLevelEinstein) (C kq : ℝ) : ℝ :=
  (E.g2 / E.g1) * (kq / (C * E.absorptionCoefficient))

/-- 【中文】$B_{12}$ 路线斜率：把细分平衡吸收系数 $B_{12}$ 而非辅助系数放入
同一吸收路线表达式，$(g_2/g_1)\,k_q/(C\,B_{12})$。细平衡成立时它等于
$k_q/(C B_{21})$，这正是左端双条件句的物理内容。
[English] $B_{12}$-route slope: the same absorption-route expression with the
detailed-balance absorption coefficient $B_{12}$ in place of the auxiliary
coefficient, $(g_2/g_1)\,k_q/(C\,B_{12})$.  Under detailed balance it equals
$k_q/(C B_{21})$; this is the physical content of the left card's biconditional. -/
noncomputable def B12RouteSlope (E : Einstein.TwoLevelEinstein) (C kq : ℝ) : ℝ :=
  (E.g2 / E.g1) * (kq / (C * E.B12))

/-! ## The explicit bridge premise / 显式桥前提 -/

/-- 【中文】**显式桥前提**。主定理 `ChemRelation.Result` 把它作为假设传入；
每一条都登记在 `report.json` 的 `bridge_premises` 与 `premise_gaps` 中：
  * B1（同一跃迁）：荧光团的两个电子能级就是左端 `TwoLevelEinstein` 的能级
    1（下）与 2（上），其简并度为 `E.g1`、`E.g2`，吸收/受激发射系数为
    `E.B12`、`E.B21`。Lean 中由参数 `E : Einstein.TwoLevelEinstein` 承载。
  * B2（辐射本征通道）：上能级的自发辐射速率为 `A21`；右端总本征速率解码为
    `k0 = A21 + knr`，其中 `knr ≥ 0` 是上能级的本征非辐射速率。
  * B3（爱因斯坦 A/B 关系）：`A21 = C * E.B21`，`0 < C`；即自发辐射速率与
    受激发射系数由同一跃迁的 A/B 转换因子联系（标准值
    $C=8\pi h\nu^3/c^3$，随辐射场约定可含 $2\pi$ 因子）。
  * B4（非负性/适用性）：`0 < E.B12`、`0 < E.B21`、`0 < kq`、`0 ≤ q`
    （`q > 0` 仅在方向性结论中使用）；左端结构的 `0 < g1`、`0 < g2` 由
    `TwoLevelEinstein` 自带。
  * B5（纯辐射分支，条件性子句）：`knr = 0`。主定理证明：在 B1–B4 下
    $K_{SV}=k_q/(C B_{21}+k_{nr})$；仅当 `knr = 0` 时它才等于爱因斯坦单系数
    预测 $k_q/(C B_{21})$，也仅在此情形下"两条吸收路线一致"等价于左端细平衡。

[English] **Explicit bridge premise.** The main theorem
`ChemRelation.Result` takes it as a hypothesis; every clause is registered in
`bridge_premises` and `premise_gaps` of `report.json`:
  * B1 (same transition): the fluorophore's two electronic levels are levels 1
    (lower) and 2 (upper) of the left `TwoLevelEinstein`, with degeneracies
    `E.g1`, `E.g2` and coefficients `E.B12`, `E.B21`; carried in Lean by the
    parameter `E : Einstein.TwoLevelEinstein`.
  * B2 (radiative intrinsic channel): the upper level's spontaneous rate is
    `A21`; the right endpoint's total intrinsic rate is decoded as
    `k0 = A21 + knr`, where `knr ≥ 0` is the upper level's intrinsic
    nonradiative rate.
  * B3 (Einstein A/B relation): `A21 = C * E.B21` with `0 < C`, i.e. the
    spontaneous and stimulated rates of the same transition are tied by the
    A/B conversion factor (standard value $C=8\pi h\nu^3/c^3$, up to a $2\pi$
    factor depending on the radiation-field convention).
  * B4 (positivity/applicability): `0 < E.B12`, `0 < E.B21`, `0 < kq`,
    `0 ≤ q` (`q > 0` is used only in the directionality corollary); the left
    structure's `0 < g1`, `0 < g2` are carried by `TwoLevelEinstein` itself.
  * B5 (purely radiative branch, conditional clause): `knr = 0`.  The main
    theorem proves $K_{SV}=k_q/(C B_{21}+k_{nr})$ under B1–B4, that this equals
    the Einstein single-coefficient prediction $k_q/(C B_{21})$ exactly when
    `knr = 0`, and that only in that case the agreement of the two absorption
    routes is equivalent to the left endpoint's detailed balance. -/
def bridgePremise (E : Einstein.TwoLevelEinstein) (A21 C knr kq : ℝ) : Prop :=
  0 < C ∧ 0 < kq ∧ 0 ≤ knr ∧ A21 = C * E.B21 ∧ 0 < E.B12 ∧ 0 < E.B21

end ChemRelation
