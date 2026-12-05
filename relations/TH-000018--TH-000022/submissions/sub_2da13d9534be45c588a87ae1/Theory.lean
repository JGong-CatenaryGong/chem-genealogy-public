/-
  ChemRelation — Theory 入口模块
  ==============================

  Relation explored / 所探索的关系
  -------------------------------
  Left 左端: TH-000018 "Mixed Inhibition" (混合抑制), version 3, namespace `MIX`.
  Right 右端: TH-000022 "Uncompetitive Inhibition" (反竞争性抑制), version 3,
  namespace `UNCOMP`.
  Relation kind / 关系类型: `implication` (proved).

  Verdict / 结论
  -------------
  在候选空间 `ChemRelation.Candidate`（全部 `V, K, S, ρ` 为正）上，左端混合抑制
  速率律经桥前提 `α_L = 1`、`β_L = ρ` 逐字化为右端反竞争速率律
  `v = V·S/(K + ρ·S)`；表观最大速率 `V/ρ`、表观 Michaelis 常数 `K/ρ`、半饱和点、
  饱和上界、关于 `S` 的严格单调性与底物渐近值都由左端定理转移得到。候选空间恰是
  使左端律成为某个反竞争律的最大参数集：若 `α_L ≠ 1` 或 `β_L ≠ α_R`，二者在某个
  `S > 0` 处不同；特别地，竞争性切片 `(α_L,β_L) = (2,1)` 不能被任何反竞争律表示，
  故右端反竞争理论不蕴含一般混合抑制理论。因此关系是单向蕴含，而非等价。
  更强地，右端已接受主声明 `UNCOMP.uncompetitive_inhibition_law` 的七项合取被
  逐项重新导出为 `ChemRelation.right_card_primary`，并由
  `ChemRelation.right_primary_type_anchor` 在类型层面核准。
  机制级：右端快速平衡机制的速率在 `S ≥ 0` 上落在左端混合律的切片上（条件于右端
  的快速平衡结构假设）；当 `ρ ≥ 1` 时每个左端切片律都由一个右端快速平衡机制实现。

  On the candidate space `ChemRelation.Candidate` (all of `V, K, S, ρ` positive),
  the left mixed-inhibition law, through the bridge premise `α_L = 1`,
  `β_L = ρ`, becomes verbatim the right uncompetitive law `v = V·S/(K + ρ·S)`;
  the apparent maximum velocity `V/ρ`, apparent Michaelis constant `K/ρ`,
  half-saturation point, saturation bound, strict monotonicity in `S` and the
  substrate asymptote are all transferred from left-endpoint theorems.  The
  candidate space is exactly the maximal set of left parameters whose law is an
  uncompetitive law: if `α_L ≠ 1` or `β_L ≠ α_R` the two laws differ at some
  `S > 0`; in particular the competitive slice `(α_L,β_L) = (2,1)` cannot be
  represented by any uncompetitive law, so the right theory does not imply the
  general mixed-inhibition theory.  The relation is therefore a one-directional
  implication, not an equivalence.  At the mechanism level, right
  rapid-equilibrium rates land on the left slice on `S ≥ 0` (conditional on the
  right rapid-equilibrium structural assumptions); for `ρ ≥ 1` every left slice
  law is realized by a right rapid-equilibrium mechanism.

  Module layout / 模块布局
  -----------------------
  * `Proofs/LeftInterface.lean` — verbatim, source-annotated copy of the left
    accepted artifact (`MIX` declarations, TH-000018 v3).
  * `Proofs/RightInterface.lean` — verbatim, source-annotated copy of the right
    accepted artifact (`UNCOMP` declarations, TH-000022 v3).
  * `Definitions.lean` — candidate space `Candidate`, bridge premise
    `bridgePremise` and the symbol-mapping definitions.
  * `Proofs.lean` — bridge identity, apparent-parameter alignment, result
    transfer (`transfer_pos`, `transfer_bound`, `transfer_half`,
    `transfer_strictMonoOn`, `transfer_tendsto`), conditional mechanism
    correspondence (`mechanism_lands`, `law_realization`) and the sharp boundary
    `boundary_iff`.
  * `Statements.lean` — primary declaration `ChemRelation.Result`
    (`ResultStatement`), the re-derived right primary conclusion
    `ChemRelation.right_card_primary` with its type anchor
    `ChemRelation.right_primary_type_anchor`, the boundary/exclusion lemmas
    `candidate_space_characterization`, `exclusion_point`, `no_converse`, and
    the nonempty concrete witnesses at `(V,K,S,ρ) = (12,2,6,4)`.
  * `Theory.lean` — this root module, importing `Statements`.

  Units / 单位
  -----------
  `V`, `v` in mol·L⁻¹·s⁻¹; `K`, `S` in mol·L⁻¹; `α`, `β`, `ρ` dimensionless;
  one coherent molar unit system, no unit conversion or activity correction.
  The relation is purely kinetic and claims no new chemistry.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.  No umbrella `Mathlib`
  import, no `sorry`/`admit`/custom axiom/`native_decide`/`unsafe`.
-/
import Statements
