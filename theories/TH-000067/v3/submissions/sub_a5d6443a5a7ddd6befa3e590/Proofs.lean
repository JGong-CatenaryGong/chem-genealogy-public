/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — proof root / 证明汇总模块.

  【中文】本文件汇总所有证明模块：有限和引理、有序对形式、能量界与 kernel
  桥接、尺寸一致性、冻核 MP2(FC)、具体见证模型。主定理位于
  `Statements.lean`。

  【English】This file aggregates all proof modules: finite-sum lemmas,
  ordered-pair form, energy bounds and kernel bridge, size consistency,
  frozen-core MP2(FC), and concrete witness models. The main theorems live in
  `Statements.lean`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Proofs.Summation
import Proofs.OrderedPair
import Proofs.EnergyBounds
import Proofs.SizeConsistency
import Proofs.FrozenCore
import Proofs.Witness
