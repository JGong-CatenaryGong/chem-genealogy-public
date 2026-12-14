/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Proofs.lean — 证明模块汇总 / aggregator of the proof modules

  【中文】本模块汇总：
  * `Proofs.Core` — 选择准则的代数性质、二阶尾项界与 $E_{\mathrm{PT2}}$ 分解；
  * `Proofs.Variational` — Rayleigh 商变分上界、扩大空间单调性与有限维基态本征值；
  * `Proofs.Examples` — 三个具体矩阵模型的精确基态能量与两个反例。

  【English】This module aggregates:
  * `Proofs.Core`: algebraic properties of the selection rule, the second-order tail
    bound, and the decomposition of $E_{\mathrm{PT2}}$;
  * `Proofs.Variational`: the Rayleigh-quotient variational upper bound, monotonicity
    under enlargement, and the finite-dimensional ground-state eigenvalue;
  * `Proofs.Examples`: exact ground-state energies of three concrete matrix models and
    two counterexamples.
-/
import Proofs.Core
import Proofs.Variational
import Proofs.Examples
