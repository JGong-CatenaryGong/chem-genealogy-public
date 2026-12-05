/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Root module of the formalization artifact. / 形式化工件的根模块。

  【中文】卡片陈述：对具有正力常数 $k_r$、$k_p$ 的不对称二抛物线电子转移模型，
  过渡态坐标为 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$。对称因子读数 $\beta=1/2$
  等价于 $q^‡=1/2$，因此当且仅当 $k_r=k_p$ 时成立。该陈述是对称特例的代数刻画，
  并不声称所有电子转移反应的 $\beta$ 都等于 $1/2$。

  [English] Card statement: for the asymmetric two-parabola electron-transfer model with
  positive force constants $k_r$ and $k_p$, the transition-state coordinate is
  $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$. The symmetry-factor reading $\beta=1/2$ is
  equivalent to $q^‡=1/2$ and hence holds if and only if $k_r=k_p$. The statement is an
  algebraic characterization of the symmetric special case; it does not assert
  $\beta=1/2$ for all electron-transfer reactions.

  模块布局 / Module layout:
  * `Definitions` — 模型接口：`TwoParabolaModel`（正力常数 `k_r`、`k_p`）、
    `reactantEnergy`（$\frac12 k_r q^2$）、`productEnergy`（$\frac12 k_p(q-1)^2$）、
    `tsCoordinate`（卡片公式 $q^‡$）、`symmetryFactor`（卡片读数 $\beta=q^‡$）、
    `IsTransitionState`（$q\in(0,1)$ 且两条抛物线能量相等）。
  * `Proofs.Basic` — 几何性质：$q^‡\in(0,1)$、恒等式
    $\sqrt{k_r}q^‡=\sqrt{k_p}(1-q^‡)$、$q^‡$ 是过渡态、$(0,1)$ 内过渡态唯一。
  * `Proofs.Symmetry` — 核心代数：$q^‡=1/2\iff k_r=k_p$，方向性
    $q^‡<1/2\iff k_p<k_r$，以及结构无关的显式形式。
  * `Proofs.Checks` — 非平凡性检查：对称模型 $\beta=1/2$、不对称模型
    $\beta=2/3\ne1/2$ 的具体见证。
  * `Statements` — 面向关系分析的公开定理接口，主定理
    `symmetryFactor_eq_half_iff`。

  [English] Module layout:
  * `Definitions` — model interface: `TwoParabolaModel` (positive force constants `k_r`,
    `k_p`), `reactantEnergy` ($\frac12 k_r q^2$), `productEnergy`
    ($\frac12 k_p(q-1)^2$), `tsCoordinate` (the card's formula $q^‡$), `symmetryFactor`
    (the card's reading $\beta=q^‡$), `IsTransitionState` ($q\in(0,1)$ and the two
    parabola energies agree).
  * `Proofs.Basic` — geometric properties: $q^‡\in(0,1)$, the identity
    $\sqrt{k_r}q^‡=\sqrt{k_p}(1-q^‡)$, $q^‡$ is a transition state, and the transition
    state in $(0,1)$ is unique.
  * `Proofs.Symmetry` — core algebra: $q^‡=1/2\iff k_r=k_p$, the direction
    $q^‡<1/2\iff k_p<k_r$, and a structure-free explicit form.
  * `Proofs.Checks` — nontriviality checks: concrete witnesses for the symmetric model
    $\beta=1/2$ and the asymmetric model $\beta=2/3\ne1/2$.
  * `Statements` — public theorem interface for relation analysis, with primary theorem
    `symmetryFactor_eq_half_iff`.
-/
import Statements
