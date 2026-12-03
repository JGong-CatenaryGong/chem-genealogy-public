import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Mixed Inhibition (TH-000018) — Definitions 混合抑制 — 定义部分
   English: This file declares the mixed-inhibition rate law and its apparent-parameter
   decomposition. All imports of the artifact are collected here.
   中文：本文件声明混合抑制速率律及其表观参数分解，工件的全部 import 集中于此。
   References 参考:
   - Enzyme inhibitor (rate equation passage), https://en.wikipedia.org/wiki/Enzyme_inhibitor
   - Mixed inhibition (Mathematical property section), https://en.wikipedia.org/wiki/Mixed_inhibition -/

namespace MIX

/-- 混合抑制速率：对正参数 `V`、`K`、`S`、`α`、`β`，速率定义为 `v = V·S/(α·K + β·S)`。
    English: The mixed-inhibition rate: for positive parameters `V`, `K`, `S`, `α`, `β`,
    the rate is `v = V·S/(α·K + β·S)`. -/
noncomputable def rate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- 表观最大速率（表观最大速度）：`V_max^app = V/β`。
    English: The apparent maximum velocity: `V_max^app = V/β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- 表观 Michaelis 常数：`K_m^app = α·K/β`。
    English: The apparent Michaelis constant: `K_m^app = α·K/β`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- 标准 Michaelis–Menten 速率形式：`v = V_m·S/(K_m + S)`。
    English: The standard Michaelis–Menten rate form: `v = V_m·S/(K_m + S)`. -/
noncomputable def michaelisMentenRate (Vm Km S : ℝ) : ℝ := Vm * S / (Km + S)

/-- 竞争性抑制速率形式（混合抑制在 `β = 1` 时的特例）：`v = V·S/(α·K + S)`。
    English: The competitive-inhibition rate form (the `β = 1` specialization):
    `v = V·S/(α·K + S)`. -/
noncomputable def competitiveRate (V K S α : ℝ) : ℝ := V * S / (α * K + S)

/-- 反竞争性抑制速率形式（混合抑制在 `α = 1` 时的特例）：`v = V·S/(K + β·S)`。
    English: The uncompetitive-inhibition rate form (the `α = 1` specialization):
    `v = V·S/(K + β·S)`. -/
noncomputable def uncompetitiveRate (V K S β : ℝ) : ℝ := V * S / (K + β * S)

/-- 纯非竞争性抑制速率形式（混合抑制在 `α = β` 时的特例）：`v = (V/β)·S/(K + S)`。
    English: The pure-noncompetitive-inhibition rate form (the `α = β` specialization):
    `v = (V/β)·S/(K + S)`. -/
noncomputable def pureNoncompetitiveRate (V K S β : ℝ) : ℝ := V / β * S / (K + S)

/-- 将混合抑制速率包装为共享 kernel 的 `ChemLean.Kernel.RateLaw` 接口对象。
    English: The mixed-inhibition rate wrapped as a shared-kernel
    `ChemLean.Kernel.RateLaw` interface object. -/
noncomputable def rateLaw (V K α β : ℝ) : ChemLean.Kernel.RateLaw where
  rate := fun S => rate V K S α β
  convention := {
    symbol := "v"
    unit := "mol/(L·s)"
    reference := "mixed inhibition (rapid equilibrium): v = V·S/(α·K + β·S)"
  }

/-- kernel 包装桥接定理：`rateLaw` 接口对象在 `S` 处的速率等于 `MIX.rate`。
    English: Kernel-wrapper bridge: the `rateLaw` interface object evaluated at `S`
    equals `MIX.rate`. -/
theorem rateLaw_rate (V K S α β : ℝ) : (rateLaw V K α β).rate S = rate V K S α β := rfl

end MIX
