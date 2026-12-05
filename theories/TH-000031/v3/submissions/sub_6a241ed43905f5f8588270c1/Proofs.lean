/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Proofs.lean — 证明模块汇总 / aggregator of proof modules

  【中文】本模块汇总各证明模块，供 `Statements.lean` 陈述层引用：
  * `Proofs.Core`：一般指数比较引理 `exp_neg_div_lt_iff`、阈值对数恒等式
    `log_threshold_eq`、势垒非负与速率正性；
  * `Proofs.Criterion`：对数比值形式的实质判据 `kIC_lt_kISC_iff_logRatio`；
  * `Proofs.Checks`：三个具体数值见证与卡片字面方向的反例
    `card_literal_form_fails`。

  [English] This module aggregates the proof modules for the statement layer
  `Statements.lean`:
  * `Proofs.Core`: the general exponential comparison lemma `exp_neg_div_lt_iff`, the
    threshold logarithm identity `log_threshold_eq`, barrier nonnegativity and rate
    positivity;
  * `Proofs.Criterion`: the substantive log-ratio criterion
    `kIC_lt_kISC_iff_logRatio`;
  * `Proofs.Checks`: three concrete numerical witnesses and the counterexample to the
    card's literal orientation, `card_literal_form_fails`.
-/
import Proofs.Core
import Proofs.Criterion
import Proofs.Checks
