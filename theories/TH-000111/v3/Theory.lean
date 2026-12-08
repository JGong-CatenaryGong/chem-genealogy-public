/-
  TH-000111 — Carnot Theorem and Reversible Efficiency
  Root module.

  The theory card fixes the model class of a cyclic heat engine exchanging heat
  only with two reservoirs held at fixed absolute temperatures `T_h > T_c > 0`:
  per cycle it absorbs `Q_h > 0` from the hot reservoir, rejects `Q_c ≥ 0` to the
  cold reservoir and delivers net work `W`, with efficiency `η = W/Q_h`.  A
  reversible Carnot engine has `η_C = 1 - T_c/T_h`; every such cyclic engine
  satisfies `η ≤ η_C`, with equality for reversible operation, equivalently
  `Q_h/T_h - Q_c/T_c ≤ 0`.  Irreversibility strictly reduces the efficiency, and
  all reversible engines between the same reservoirs share one efficiency.

  The artifact is organised as follows.

  * `Definitions.lean` fixes the model class: `Reservoirs` (the two fixed
    temperatures with `0 < T_c < T_h`, and a bridge from the shared kernel
    `ThermoState`), `Engine r` (the two heat exchanges and the net work with the
    first law `W = Q_h - Q_c` as an explicit field), the bookkeeping quantities
    `eff`, `carnotEff`, `heatRatio`, `clausius`, `entropyProduction`, the
    predicates `Admissible` (`σ ≥ 0`), `Reversible` (`σ = 0`), `Irreversible`
    (`σ > 0`), `IsSingleReservoir` (`Q_c = 0`), `OperationallyReversible`, the
    cycle operations `reverse`, `composite`, `scale`, the reversible reference
    device `carnotReference` and the coupled device `absorbingComposite`.
  * `Proofs.lean` proves the master identity `η_C - η = (T_c/Q_h)·σ`, derives the
    Carnot bound and its equality/strictness refinements, shows that the bound is
    equivalent to the card's Clausius form, proves that all reversible cycles
    share `η_C`, and carries out the composite-engine argument: a cycle with
    negative entropy production, coupled to the reversed reversible device,
    becomes a single-reservoir cycle with positive work, so the single-reservoir
    Kelvin–Planck statement alone implies the Clausius inequality and hence the
    Carnot bound.
  * `Statements.lean` states the card-level capstone `carnot_theorem`, the
    Kelvin–Planck route, the strict-reduction statement, the common-efficiency
    statement, and concrete witnesses on `T_h = 400 K`, `T_c = 300 K` with exact
    numerical efficiencies (`1/4` and `1/5`), a super-Carnot engine excluded by
    the second law, and a single-reservoir engine with positive work excluded by
    Kelvin–Planck.
  * `Theory.lean` (this file) imports the modules as the entry point.

  Fidelity.  The cycle first law is the field `Engine.energy_balance`; the second
  law enters only through the explicit hypotheses `Admissible e` (entropy form)
  or the Kelvin–Planck hypothesis `hKP` (single-reservoir form), and the two are
  proved equivalent on this model class.  Nothing else is assumed: no equation of
  state, no working substance, no numerical standard state, no property of `Q_h`
  or `Q_c` beyond the signs stated by the card.  The additional hypotheses are
  recorded in `report.json.premise_gaps`.

  理论卡 TH-000111 —— Carnot 定理与可逆热机效率，根模块。

  理论卡固定如下模型类：循环热机只与两个温度固定为 `T_h > T_c > 0` 的热源交换热量，
  每个循环从高温热源吸收 `Q_h > 0`、向低温热源放出 `Q_c ≥ 0`、输出净功 `W`，效率
  `η = W/Q_h`。可逆 Carnot 热机满足 `η_C = 1 - T_c/T_h`；任意这样的循环热机满足
  `η ≤ η_C`，可逆运行时取等号，等价地 `Q_h/T_h - Q_c/T_c ≤ 0`。不可逆性严格降低
  效率，且相同热源间的一切可逆热机共享同一效率。

  工件组织如下。

  * `Definitions.lean` 固定模型类：`Reservoirs`（两个固定温度与 `0 < T_c < T_h`，
    以及从共享 kernel `ThermoState` 的桥接）、`Engine r`（两次热交换与净功，第一
    定律 `W = Q_h - Q_c` 为显式字段）、记账量 `eff`、`carnotEff`、`heatRatio`、
    `clausius`、`entropyProduction`、谓词 `Admissible`（`σ ≥ 0`）、`Reversible`
    （`σ = 0`）、`Irreversible`（`σ > 0`）、`IsSingleReservoir`（`Q_c = 0`）、
    `OperationallyReversible`、循环运算 `reverse`、`composite`、`scale`、可逆参考
    器件 `carnotReference` 与耦合器件 `absorbingComposite`。
  * `Proofs.lean` 证明主恒等式 `η_C - η = (T_c/Q_h)·σ`，导出 Carnot 上限及其等号与
    严格性精细化，证明该上限与理论卡的 Clausius 形式等价，证明一切可逆循环共享
    `η_C`，并完成复合热机论证：熵产生为负的循环与反向可逆器件耦合后成为输出正功的
    单热源循环，故仅凭单热源 Kelvin–Planck 陈述即可推出 Clausius 不等式，从而推出
    Carnot 上限。
  * `Statements.lean` 陈述卡片级总定理 `carnot_theorem`、Kelvin–Planck 路线、
    严格降低陈述、共同效率陈述，以及 `T_h = 400 K`、`T_c = 300 K` 上的具体见证：
    精确数值效率（`1/4` 与 `1/5`）、被第二定律排除的超 Carnot 热机、被
    Kelvin–Planck 排除的输出正功单热源热机。
  * `Theory.lean`（本文件）作为入口 import 上述模块。

  忠实性。循环第一定律是字段 `Engine.energy_balance`；第二定律只通过显式假设
  `Admissible e`（熵形式）或 Kelvin–Planck 假设 `hKP`（单热源形式）进入，并已证明
  两者在本模型类上等价。除此之外不作任何假设：没有状态方程、没有工质、没有数值标准
  态、也没有卡片所述符号之外的 `Q_h`、`Q_c` 性质。额外假设均记录于
  `report.json.premise_gaps`。
-/
import Definitions
import Proofs
import Statements
