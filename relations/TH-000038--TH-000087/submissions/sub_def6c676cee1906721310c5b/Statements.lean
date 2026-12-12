/-
  Statements of the Stern–Volmer ⟷ Franck–Condon relation.

  Stern–Volmer ⟷ Franck–Condon 关系的命题陈述。
-/
import Definitions

noncomputable section

namespace ChemRelation

/-- ① 左理论的仿射律：`I₀/I = 1 + K_SV q`。
    ① The left theory's affine law: `I₀/I = 1 + K_SV q`. -/
def affineLaw (k0 kq q : ℝ) : Prop :=
  SternVolmer.sternVolmerRatio k0 kq q = 1 + SternVolmer.sternVolmerConstant k0 kq * q

/-- ② 右理论的零次权重就是存活因子：`P_0 = e^{-K_SV q}`。
    ② The right theory's zeroth weight is the survival factor: `P_0 = e^{-K_SV q}`. -/
def poissonZero (k0 kq q : ℝ) : Prop :=
  poissonWeightZero k0 kq q = Real.exp (-(SternVolmer.sternVolmerConstant k0 kq * q))

/-- ③ 一阶界：Stern–Volmer 直线始终不高于 Poisson 存活比。
    ③ First-order bound: the Stern–Volmer line never exceeds the Poisson survival ratio. -/
def firstOrderBound (k0 kq q : ℝ) : Prop :=
  SternVolmer.sternVolmerRatio k0 kq q ≤ survivalRatio k0 kq q

/-- ④ 紧性：等号只在 `K_SV q = 0` 时成立，即稀释极限。
    ④ Sharpness: equality holds only when `K_SV q = 0`, i.e. in the dilute limit. -/
def sharpness (k0 kq q : ℝ) : Prop :=
  (SternVolmer.sternVolmerRatio k0 kq q = survivalRatio k0 kq q ↔
    SternVolmer.sternVolmerConstant k0 kq * q = 0)

/-- 关系的主命题：在 `k₀ ≠ 0` 下，仿射律、零次权重、一阶界与紧性同时成立。
    The main proposition: for `k₀ ≠ 0` the affine law, the zeroth weight, the
    first-order bound and sharpness hold together. -/
def Result (k0 kq q : ℝ) : Prop :=
  k0 ≠ 0 → affineLaw k0 kq q ∧ poissonZero k0 kq q ∧ firstOrderBound k0 kq q ∧
    sharpness k0 kq q

/-- 非空见证：`k₀ = 2`、`k_q = 3`、`q = 4` 给出 `I₀/I = 7`、`K_SV = 3/2`、
    期望猝灭数 `6`，故 `7 < e⁶`；`q = 0` 时两者都等于一。

    Nonempty witness: `k₀ = 2`, `k_q = 3`, `q = 4` give `I₀/I = 7`, `K_SV = 3/2`
    and expected quencher count `6`, so `7 < e⁶`; at `q = 0` both equal one. -/
def witnessStatement : Prop :=
  SternVolmer.sternVolmerRatio 2 3 4 = 7 ∧
  SternVolmer.sternVolmerConstant 2 3 = 3 / 2 ∧
  poissonWeightZero 2 3 4 = Real.exp (-6) ∧
  SternVolmer.sternVolmerRatio 2 3 4 < survivalRatio 2 3 4 ∧
  SternVolmer.sternVolmerRatio 2 3 0 = survivalRatio 2 3 0

end ChemRelation
