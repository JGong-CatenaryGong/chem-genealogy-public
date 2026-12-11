/-
  Relation artifact — root module `ChemRelation`.

  Task: explore the formal relation between

  * TH-000128, "Wegscheider Cycle Conditions for Detailed Balance" (left,
    namespace `WEG`), version 1, submission `sub_7d9f4422b47da4715b90e53a`; and
  * TH-000130, "Complex-Balanced Equilibria and the Logarithmic Lyapunov
    Function" (right, namespace `CBLYAP`), version 1, submission
    `sub_462ff927f655d269990758c7`.

  Fixed relation layout:

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (`theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — symbol mapping (`toMassAction`), bridge premise
    (`IsWegscheiderRealization`), the right card's complex-balance predicate, and
    the shared convention record;
  * `Proofs.lean` — proved bridge lemmas: flux translation
    (`forwardFlux_eq` / `reverseFlux_eq`), predicate equivalence
    (`pairBalanced_iff_detailedBalance`), complex balance
    (`pairBalanced_implies_complexBalance`,
    `detailedBalance_implies_complexBalance`), composition with the left main
    theorem (`wegscheider_of_pairBalanced`), the right Lyapunov certificate
    (`lyapunov_certificate`), the log-ratio form
    (`netDetailedBalance_iff_logRatio_eq_zero`), and gradient orthogonality
    (`gradient_pairing_eq_zero`);
  * `Statements.lean` — the main declaration `ChemRelation.Result` (conclusion
    packed as `ChemRelation.ResultProp`), the non-empty concrete witness
    `ChemRelation.witness_Result` with numeric checks
    (`ChemRelation.witness_numbers`), and the compatibility boundary
    (`unbalanced_no_detailedBalance`, `unbalanced_no_pairBalanced`,
    `unbalanced_distinguishable`);
  * `Theory.lean` (this file) — entry point.

  ## Relation established

  `conditionalComposition`.  On the candidate space of a finite reversible ideal
  mass-action network whose integer stoichiometry, rate constants and positivity
  data are shared by both formalizations (bridge `IsWegscheiderRealization`), the
  right theory's formal pair balance `PairBalanced cs` and the left theory's
  `DetailedBalance cs` are *the same predicate* (`forwardFlux_eq`,
  `reverseFlux_eq`, `pairBalanced_iff_detailedBalance`).  Consequently one and the
  same balance premise simultaneously yields

  * the left theory's Wegscheider conditions `∏_r K_r^{λ_r} = 1` and
    `∑_r λ_r log K_r = 0` for every integer cycle relation `λ` (through
    `WEG.ReversibleNetwork.weg_main`), and
  * the right theory's Lyapunov certificate `V(c) ≥ 0`, `V(c) = 0 ↔ c = c*`, and
    nonpositive dissipation (through `CBLYAP.Card.card_lyapunov` and
    `CBLYAP.Card.dissipation_nonpos_statement`).

  The right card's *textual* complex-balance premise is implied by the same
  balance (`pairBalanced_implies_complexBalance`,
  `detailedBalance_implies_complexBalance`), so the composition is not an artefact
  of the right formalization's stronger pair-balance choice.

  ## What is *not* claimed

  The relation is **not** a result equivalence and **not** a model equivalence of
  the two theories: the left theory constrains rate-constant ratios through the
  integer cycle space, the right theory produces a convex Lyapunov function along
  trajectories; neither object is definable from the other without the bridge.
  In particular:

  * no converse is proved: the Wegscheider conditions are *not* shown here to
    imply the existence of a positive detailed-balanced concentration (that
    classical converse needs a linear-algebra argument over the cycle space that
    neither artefact formalizes);
  * the right theory's trajectory-level reading of `dV/dt ≤ 0` still rests on
    standard ODE solution theory (the right premise gap is preserved, not
    discharged);
  * the left theory's finiteness assumption (`[Fintype Species] [Fintype R]`,
    instantiated at `Fin n`, `Fin m`) is carried over unchanged.

  ## Distinguishability when the premise fails

  `ChemRelation.unbalanced_distinguishable` exhibits a network with the same
  stoichiometry and cycle relation but `K₀K₁ = 2 ≠ 1`.  No positive concentration
  is detailed-balanced for it (`unbalanced_no_detailedBalance`), and no positive
  concentration is pair-balanced either (`unbalanced_no_pairBalanced`), so the
  right dissipation certificate is unavailable; nevertheless the right theory's
  premise-free convexity statement `CBLYAP.Card.card_lyapunov` still holds.  The
  two sides are therefore distinguishable exactly by whether the shared balance
  premise holds.

  【中文】根模块。已建立的关系是 `conditionalComposition`（条件组合）：在两侧共享
  整数化学计量、速率常数与正性数据的有限可逆理想 mass-action 网络候选空间上
  （桥 `IsWegscheiderRealization`），右理论形式化的逐对平衡 `PairBalanced cs` 与
  左理论的 `DetailedBalance cs` 是同一个谓词；因此同一个平衡前提同时给出左理论的
  Wegscheider 条件（乘积与对数形式，经 `WEG.ReversibleNetwork.weg_main`）与右理论
  的 Lyapunov 证书（`CBLYAP.Card.card_lyapunov`、
  `CBLYAP.Card.dissipation_nonpos_statement`）。右卡片文字的复平衡前提也被同一平衡
  蕴含，故本组合不是右工件加强前提的假象。

  不声称的内容：本关系不是结果等价，也不是两理论整体的模型等价——左理论通过整数
  循环空间约束速率常数之比，右理论沿轨道给出凸 Lyapunov 函数，二者离开桥都不可
  互相定义。特别地：未证明 Wegscheider 条件蕴含正细致平衡态的存在（该经典逆命题
  需要循环空间上的线性代数论证，两工件都未形式化）；右理论"沿轨道 `dV/dt ≤ 0`"的
  时间积分读法仍依赖标准 ODE 解理论（右工件的前提缺口被保留而非消除）；左理论的
  有限性假设（`[Fintype Species] [Fintype R]`，此处实例化为 `Fin n`、`Fin m`）原样
  继承。

  前提失效时的可区分性：`unbalanced_distinguishable` 给出一个化学计量与循环关系
  相同、但 `K₀K₁ = 2 ≠ 1` 的网络；它没有正细致平衡态、也没有正逐对平衡态，故右理论
  的耗散证书不可用，而右理论无需平衡前提的凸性结论仍成立。两侧恰好由共享平衡前提
  是否成立来区分。
-/
import Statements
