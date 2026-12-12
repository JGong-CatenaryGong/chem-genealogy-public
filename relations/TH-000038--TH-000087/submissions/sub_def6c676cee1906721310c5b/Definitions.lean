/-
  Relation: Stern–Volmer quenching (TH-000038, `SternVolmer`) and the
  Franck–Condon / Huang–Rhys Poisson distribution (TH-000087, `FCPOIS`).

  The left theory states the affine law `I₀/I = 1 + K_SV q` with
  `K_SV = k_q/k_0`.  The right theory states that the vibrational overlap
  intensities are Poisson weights `P_v = e^{-S} S^v / v!` normalized to one,
  with mean `S`.

  This file fixes the bridge object: the survival ratio of a quencher-count
  Poisson law whose `v = 0` weight is exactly the right theory's `P_0`.  The
  Stern–Volmer line is then the tangent of that exponential at `q = 0`.

  关系：Stern–Volmer 猝灭（TH-000038，`SternVolmer`）与 Franck–Condon /
  Huang–Rhys Poisson 分布（TH-000087，`FCPOIS`）。

  左理论给出仿射律 `I₀/I = 1 + K_SV q`，`K_SV = k_q/k_0`；右理论给出振动
  重叠强度是 Poisson 权重 `P_v = e^{-S} S^v / v!`，归一化为一、均值为 `S`。

  本文件固定桥接对象：猝灭计数服从 Poisson 律时的存活比，其 `v = 0` 权重
  恰为右理论的 `P_0`。Stern–Volmer 直线于是是该指数在 `q = 0` 处的切线。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace ChemRelation

/-- Survival ratio of the Poisson quencher-count law: if the expected number of
quenching events over the intrinsic lifetime is `K_SV q`, the ratio of the
unquenched to the quenched survival probability is `exp (K_SV q)`.

    猝灭计数服从 Poisson 律时的存活比：若本征寿命内的期望猝灭事件数为
    `K_SV q`，则未猝灭与已猝灭存活概率之比为 `exp (K_SV q)`。 -/
def survivalRatio (k0 kq q : ℝ) : ℝ :=
  Real.exp (SternVolmer.sternVolmerConstant k0 kq * q)

/-- The right theory's `v = 0` intensity at the Poisson mean `K_SV q`: the
probability of zero quenching events.

    右理论在 Poisson 均值 `K_SV q` 处的 `v = 0` 强度：零次猝灭事件的概率。 -/
def poissonWeightZero (k0 kq q : ℝ) : ℝ :=
  FCPOIS.fcIntensity (SternVolmer.sternVolmerConstant k0 kq * q) 0

end ChemRelation
