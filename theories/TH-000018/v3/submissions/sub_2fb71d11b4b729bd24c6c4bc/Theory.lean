import Definitions
import Proofs
import Statements

/- Mixed Inhibition (TH-000018) — Theory 混合抑制
   Theory card: TH-000018, "Mixed Inhibition"（混合抑制）, version 3, abbreviation MIX.
   Entry file of the formalization artifact: it imports the three content modules
   (`Definitions`, `Proofs`, `Statements`) and carries the human-facing summary.
   入口文件：导入三个内容模块（`Definitions`、`Proofs`、`Statements`），
   并在注释中给出面向读者的总结。 -/

/- Statement (card, English): For positive `V`, `K`, `S`, `α`, and `β`, the
   mixed-inhibition rate is `v = V·S/(α·K + β·S)`. The competitive case is `β = 1`,
   the uncompetitive case is `α = 1`, and the pure noncompetitive case is `α = β`.
   These identifications are algebraic specializations of the declared
   rapid-equilibrium rate law; they do not imply that a real inhibitor must fall into
   one of these ideal categories.

   陈述（理论卡，中文）：对正的 `V`、`K`、`S`、`α`、`β`，混合抑制速率为
   `v = VS/(αK + βS)`。竞争性对应 `β = 1`，反竞争性对应 `α = 1`，纯非竞争性对应
   `α = β`。这些识别只是所声明快速平衡速率律的代数特例，并不意味着实际抑制剂必然
   属于某一理想类别。

   Artifact layout 工件布局:
   - `Definitions.lean` — imports and all declarations: `MIX.rate`,
     `MIX.apparentVmax`, `MIX.apparentKm`, `MIX.michaelisMentenRate`,
     `MIX.competitiveRate`, `MIX.uncompetitiveRate`, `MIX.pureNoncompetitiveRate`,
     the kernel wrapper `MIX.rateLaw` (a `ChemLean.Kernel.RateLaw`) and its
     definitional bridge `MIX.rateLaw_rate`.
   - `Proofs.lean` — auxiliary lemmas (`MIX.denom_pos`, `MIX.rate_pos`,
     `MIX.apparentVmax_pos`, `MIX.apparentKm_pos`, `MIX.michaelisMenten_half`,
     `MIX.apparentVmax_sub_rate`, `MIX.rate_sub_rate`) and the numeric
     nontriviality checks (`MIX.numeric_check_*`).
   - `Statements.lean` — the main theorems, headed by the primary declaration
     `MIX.rate_eq_apparent` (apparent-parameter decomposition of the rate law),
     followed by `MIX.half_max_at_apparentKm`, `MIX.rate_lt_apparentVmax`,
     `MIX.rate_strictMono`, the three specialization theorems
     `MIX.rate_eq_competitive`, `MIX.rate_eq_uncompetitive`,
     `MIX.rate_eq_pureNoncompetitive`, and the apparent-parameter identifications
     `MIX.competitive_apparentVmax`, `MIX.competitive_apparentKm`,
     `MIX.uncompetitive_apparentKm`, `MIX.pureNoncompetitive_apparentKm`.

   Units and conventions 单位与约定:
   `V` (maximum velocity) and `v` (rate) carry units mol/(L·s); `K` (Michaelis
   constant) and `S` (substrate concentration) carry units mol/L; `α` and `β` are
   dimensionless inhibitor factors. The formalization uses real numbers in this
   coherent molar unit system with no unit conversion, activity correction, or
   thermodynamic standard state; the relation is purely kinetic.
   `V`（最大速率）与 `v`（速率）的单位为 mol/(L·s)；`K`（Michaelis 常数）与
   `S`（底物浓度）的单位为 mol/L；`α`、`β` 为无量纲抑制因子。形式化在该统一摩尔
   单位制下使用实数，不作单位换算、活度修正，也不涉及热力学标准态；本关系纯属动力学。

   Scope and non-claims 范围与非主张:
   No new chemistry is claimed by this imported formalization. The competitive,
   uncompetitive, and pure-noncompetitive identifications are one-directional
   parameter specializations of the declared rate law; no converse is proved, and no
   claim is made that a real inhibitor must fall into one of these ideal categories.
   本形式化为导入理论，不主张新的化学内容。竞争性、反竞争性与纯非竞争性识别是所声明
   速率律的单向参数特例；不证明任何反向蕴含，也不主张实际抑制剂必然属于某一理想类别。

   References 参考:
   - Enzyme inhibitor (rate equation passage), https://en.wikipedia.org/wiki/Enzyme_inhibitor
   - Mixed inhibition (Mathematical property section), https://en.wikipedia.org/wiki/Mixed_inhibition -/
