/-
  Reactive-flux theory (TH-000011), statements.

  Primary declaration `ReactiveFlux.signedFlux_ne_two_mul_oneSidedFlux`: for
  every positive rational velocity `v`, the symmetric velocity pair `[v, -v]`
  violates the identity `signedFlux = 2 * oneSidedFlux`.

  This is a model-level counterexample to an algebraic identification.  It
  does not define a complete reactive-flux rate constant, does not compute a
  flux correlation function, and does not refute flux correlation methods.

  反应流理论（TH-000011）陈述文件。

  主声明 `ReactiveFlux.signedFlux_ne_two_mul_oneSidedFlux`：对任意正有理速度
  `v`，对称速度对 `[v, -v]` 违反恒等式 `signedFlux = 2 * oneSidedFlux`。

  这是针对一个代数等同的模型层面反例。它不定义完整的反应流速率常数，不计算
  通量关联函数，也不否定通量关联方法本身。
-/
import Proofs

namespace ReactiveFlux

/-- The card's counterexample: for any positive rational velocity `v`, the
symmetric pair `[v, -v]` has signed total flux `0` and one-sided positive flux
`v`, so `signedFlux = 2 * oneSidedFlux` fails on it.

理论卡的反例：对任意正有理速度 `v`，对称对 `[v, -v]` 的带符号总通量为 `0`、
单向正通量为 `v`，因此 `signedFlux = 2 * oneSidedFlux` 在该对上不成立。 -/
theorem signedFlux_ne_two_mul_oneSidedFlux (v : ℚ) (hv : 0 < v) :
    signedFlux (symmetricPair v) ≠ 2 * oneSidedFlux (symmetricPair v) :=
  signedFlux_ne_two_mul_oneSidedFlux_of_pos v hv

/-- Universal form of the counterexample: the disputed identity is not valid
for all velocity samples.

反例的普遍形式：被质疑的恒等式并非对所有速度样本成立。 -/
theorem fluxIdentity_false :
    ¬ ∀ vs : VelocitySample, FluxIdentity vs :=
  not_forall_fluxIdentity

end ReactiveFlux
