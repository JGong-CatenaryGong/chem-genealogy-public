/-
  Theory TH-000029 — Goldschmidt Rule (Goldschmidt 规则)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh): 对 Goldschmidt 容差因子
  t=(r_A+r_O)/(sqrt(2)(r_B+r_O))，设 r_B+r_O>0，则 lo≤t≤hi 等价于
  lo·sqrt(2)(r_B+r_O)−r_O≤r_A≤hi·sqrt(2)(r_B+r_O)−r_O。该结论是所声明
  离子半径模型的代数半径窗口判据，并不保证区间内任何组成都能形成稳定
  钙钛矿；电子结构、容差因子之外的几何因素和温度效应不在陈述范围内。

  Theory Card (statement_en): For the Goldschmidt tolerance factor
  t=(r_A+r_O)/(sqrt(2)(r_B+r_O)) with r_B+r_O>0, the condition lo≤t≤hi is
  equivalent to lo sqrt(2)(r_B+r_O)-r_O≤r_A≤hi sqrt(2)(r_B+r_O)-r_O. This is
  an algebraic radius-window criterion for the declared ionic-radius model.
  It does not assert that any composition inside the interval forms a stable
  perovskite; electronic, tolerance-factor, and temperature effects are
  outside the statement.

  Module layout / 模块结构:
  * `Definitions` — `toleranceFactor`, `idealASiteDistance`,
    `withinTolerance`, `radiusWindow`, and window membership;
  * `Proofs.Algebra` — the real algebra of the criterion: the two one-sided
    divisibility equivalences, the two-sided biconditional, the value
    preimage `t = c ↔ rA = c sqrt 2 (rB+rO) - rO`, endpoint attainment,
    strict monotonicity in `rA`, and nonemptiness of the window;
  * `Proofs` — card-level interface results: tolerance condition iff window
    membership, window as the exact preimage of `[lo,hi]`, and window
    nesting under interval inclusion;
  * `Statements` — the primary theorem `goldschmidtRule` (exact card
    statement), its window form `goldschmidtRule_window`, and concrete
    non-triviality witnesses in `Goldschmidt.Examples`.

  Scope notes / 范围说明: the card is an algebraic radius-window criterion
  for the declared ionic-radius model. It does not assert that any
  composition inside the interval forms a stable perovskite; electronic,
  geometric factors beyond the tolerance factor, and temperature effects
  are outside the statement. Those boundaries are recorded in
  `report.json` (`premise_gaps`, `limitations`) and are not encoded as
  hidden hypotheses. The only explicit premise is `0 < rB + rO`, exactly
  as in the card.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  The artifact imports only `Mathlib.Analysis.Real.Sqrt` and
  `Mathlib.Order.Interval.Set.Defs` plus tactic/order modules listed in the
  proof files; the umbrella `Mathlib` module is deliberately avoided. No
  kernel module is imported because kernel-1.0.0 exposes no ionic-radius or
  tolerance-factor interface; all local definitions are listed in
  `manifest.json.provisional_definitions`.
-/
import Statements
