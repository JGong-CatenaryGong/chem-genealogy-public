/-
  Reactive-flux theory (TH-000011), theory root.

  The package formalizes one algebraic point of reactive-flux theory: the
  signed total velocity flux and the one-sided positive velocity flux are
  distinct functionals, so the identity `signedFlux = 2 * oneSidedFlux` fails
  on the symmetric velocity pair `[v, -v]` for every positive rational `v`.
  See `Statements.lean` for the primary declaration
  `ReactiveFlux.signedFlux_ne_two_mulOneSidedFlux`.

  反应流理论（TH-000011）理论根文件。

  本包形式化反应流理论的一个代数要点：带符号总速度通量与单向正速度通量是
  不同的泛函，因此对任意正有理 `v`，恒等式 `signedFlux = 2 * oneSidedFlux`
  在对称速度对 `[v, -v]` 上失败。主声明见 `Statements.lean` 中的
  `ReactiveFlux.signedFlux_ne_two_mulOneSidedFlux`。
-/
import Definitions
import Proofs
import Statements
