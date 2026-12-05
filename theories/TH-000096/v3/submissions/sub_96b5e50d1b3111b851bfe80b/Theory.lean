/-
  Theory TH-000096 — Fluorescence Phasor Universal Semicircle
  Root module.

  The artifact formalizes the card's frequency-domain phasor statement:

  1. For `I(t)=I0 exp(-t/τ)` with `I0>0`, `τ>0` and `ω≥0`, the measured
     normalized moments satisfy
       `g = 1/(1+(ωτ)^2)`, `s = ωτ/(1+(ωτ)^2)`.
  2. Consequently `(g-1/2)^2+s^2 = 1/4`, `0 < g ≤ 1`, and `s ≥ 0`:
     the ideal phasor lies on the universal semicircle, independently of the
     lifetime and of the modulation frequency.
  3. Any finite nonnegative normalized mixture of such points is a convex
     combination, hence lies in the convex hull of the component phasors and
     in the same closed disk centered at `(1/2,0)` with radius `1/2`.
  4. Instrument response and background are not modeled; the kernel convention
     `fluorescenceConvention` records explicitly that they must be removed
     before the ideal-decay conclusions are applied.

  The two additional hypotheses `I0>0` and `ω≥0` are explicit theorem
  arguments and are recorded in `report.json.premise_gaps`; they are not hidden
  in a structure.  The card itself only says `τ>0`, but its conclusions
  `g≤1` and `s≥0` require a nonnegative angular frequency, and the ratio
  defining `g,s` requires a nonzero normalizing integral.

  理论卡 TH-000096 —— 荧光寿命相量的普适半圆，根模块。

  本工件形式化理论卡的频率域相量陈述：

  1. 对 `I(t)=I0 exp(-t/τ)`（`I0>0`、`τ>0`、`ω≥0`），测得的归一化矩满足
       `g = 1/(1+(ωτ)^2)`、`s = ωτ/(1+(ωτ)^2)`。
  2. 因此 `(g-1/2)^2+s^2 = 1/4`、`0 < g ≤ 1`、`s ≥ 0`：理想相量位于
     普适半圆上，与寿命和调制频率无关。
  3. 任意有限非负归一化混合都是凸组合，因而位于各分量相量的凸包内，
     并位于以 `(1/2,0)` 为圆心、半径 `1/2` 的同一闭圆盘内。
  4. 不建模仪器响应和背景；kernel 约定 `fluorescenceConvention` 显式记录
     在应用理想衰减结论前必须扣除它们。

  额外假设 `I0>0` 与 `ω≥0` 作为定理的显式参数，并记入
  `report.json.premise_gaps`，未藏入结构。理论卡本身只写 `τ>0`，但其结论
  `g≤1` 与 `s≥0` 需要非负角频率，而 `g,s` 的比值定义需要归一化积分非零。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
