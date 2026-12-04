/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000015 "Competitive Inhibition" (竞争性抑制, namespace `COMP`, version 3),
    interface copy `Proofs/LeftInterface.lean`, and
  * TH-000020 "Quasi-Steady-State Approximation" (准稳态近似, namespace `QSSA`,
    version 3), interface copy `Proofs/RightInterface.lean`.

  The two accepted card-level results are

      left  (competitive inhibition):  v_C(S) = V·S/(α·K + S)
                                       = COMP.competitiveRate V K S α,
      right (QSSA / uninhibited MM):   v_Q(S) = V_max·S/(K_m + S)
                                       = QSSA.Mechanism.qssaRate M S
                                       = QSSA.Mechanism.mmRate M S.

  Chemically, the left card describes a single-site enzyme in the presence of a
  competitive inhibitor (α = 1 + I/K_i > 1, apparent Michaelis constant α·K,
  apparent maximum velocity V unchanged), while the right card describes the
  *same* single-substrate Michaelis–Menten mechanism with **no inhibitor at
  all**, derived by the quasi-steady-state approximation d[ES]/dt ≈ 0.

  ## Candidate space / 候选空间

  The candidate space is the set of pairs

      (COMP.competitiveRate V K · α, QSSA.Mechanism.qssaRate M ·)

  for positive `V`, `K`, `α` and a QSSA mechanism `M` with positive rate
  constants, compared on the shared steady-state rate observable `v(S)` for
  `S ≥ 0` (strict statements at `S > 0`), in one coherent molar unit system
  (mol/L, mol/(L·s)).  No trajectories, no free-enzyme concentrations and no
  internal fractions are compared.

  ## Bridge premises / 桥前提

  * **B1** `MatchedBridge` — one shared substrate variable `S` and one shared
    uninhibited maximum-velocity parameter `V` (mol·L⁻¹·s⁻¹) together with one
    shared uninhibited Michaelis constant `K` (mol·L⁻¹).
  * **B2** `MatchedBridge.V_eq` / `MatchedBridge.K_eq` — the identification
    `V = M.Vmax` and `K = M.Km` with the QSSA mechanism's own derived constants
    `V_max = k₂E_T` and `K_m = (k₋₁+k₂)/k₁`.  Neither Theory Card asserts this
    cross-theory identification; it is an explicit field of the bridge and an
    explicit hypothesis of every comparison theorem.
  * **B3** `MatchedBridge.alpha_pos` — the competitive card's inhibition factor
    is a positive dimensionless parameter, carried as an explicit field.  `α = 1`
    is the *zero-inhibitor slice* (`I = 0`), `α > 1` the strict-inhibition
    regime.  The QSSA card has no inhibitor parameter at all, so no
    identification of `α` with any QSSA quantity is made.

  ## Symbol mapping / 符号映射

  | left (TH-000015, `COMP`)                | right (TH-000020, `QSSA`)                     |
  | -------------------------------------- | --------------------------------------------- |
  | `COMP.competitiveRate V K S α`          | `QSSA.Mechanism.qssaRate M S`                 |
  | `V` (uninhibited maximum velocity)      | `M.Vmax = k₂·E_T`                             |
  | `K` (uninhibited Michaelis constant)    | `M.Km = (k₋₁+k₂)/k₁`                          |
  | substrate `S`                           | substrate `S` (the argument of `qssaRate`)    |
  | `α` (competitive inhibition factor)     | — (no QSSA counterpart; bridge keeps it free) |
  | `COMP.apparentKm K α 1 = α·K`           | decoded Michaelis constant `α·K` (see below)  |
  | `COMP.apparentVmax V 1 = V`             | `M.Vmax` (the `S → ∞` asymptote)              |

  Units / 单位: `V`, `Vmax` in mol/(L·s); `K`, `Km`, `S` in mol/L; `α`
  dimensionless.  Lean computes over bare reals and performs no unit
  conversion.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- 匹配参数桥 `MatchedBridge`（中文）：把竞争性抑制卡片级速率律
`COMP.competitiveRate V K S α` 与 QSSA 卡片级速率律
`QSSA.Mechanism.qssaRate M S` 放在同一个底物变量 `S`、同一个未抑制最大速率参数
`V` 与同一个未抑制 Michaelis 常数 `K` 下比较。字段 `V_eq`、`K_eq` 是显式的
参数识别 `V = M.Vmax`、`K = M.Km`（桥前提 B2）；`alpha_pos` 是竞争性抑制因子
的正性（桥前提 B3）。该结构不假定 `α` 等于任何 QSSA 量。

Matched-parameter bridge: the competitive-inhibition card-level rate law
`COMP.competitiveRate V K S α` and the QSSA card-level rate law
`QSSA.Mechanism.qssaRate M S` are compared on the same substrate variable `S`,
the same uninhibited maximum-velocity parameter `V` and the same uninhibited
Michaelis constant `K`.  The fields `V_eq` and `K_eq` are the explicit
parameter identifications `V = M.Vmax` and `K = M.Km` (bridge premise B2);
`alpha_pos` is the positivity of the competitive inhibition factor (bridge
premise B3).  The structure never assumes that `α` equals any QSSA quantity. -/
structure MatchedBridge where
  /-- 右端 QSSA 机制（携带其速率常数与酶守恒）。The right-hand QSSA mechanism. -/
  M : QSSA.Mechanism
  /-- 共享的未抑制最大速率参数 `V`（mol·L⁻¹·s⁻¹）。Shared uninhibited maximum velocity. -/
  V : ℝ
  /-- 共享的未抑制 Michaelis 常数 `K`（mol·L⁻¹）。Shared uninhibited Michaelis constant. -/
  K : ℝ
  /-- 左端竞争性抑制因子 `α`（无量纲）。Left competitive inhibition factor. -/
  alpha : ℝ
  /-- 桥前提 B2：`V = M.Vmax`。Bridge premise B2: `V = M.Vmax`. -/
  V_eq : V = M.Vmax
  /-- 桥前提 B2：`K = M.Km`。Bridge premise B2: `K = M.Km`. -/
  K_eq : K = M.Km
  /-- 桥前提 B3：`0 < α`。Bridge premise B3: `0 < alpha`. -/
  alpha_pos : 0 < alpha

namespace MatchedBridge

variable (B : MatchedBridge)

/-- 左侧（竞争性抑制）速率观测量（中文）：`COMP.competitiveRate V K S α`。

Left (competitive-inhibition) rate observable `COMP.competitiveRate V K S α`. -/
noncomputable def leftRate (S : ℝ) : ℝ :=
  COMP.competitiveRate B.V B.K S B.alpha

/-- 右侧（QSSA）速率观测量（中文）：`QSSA.Mechanism.qssaRate M S`。

Right (QSSA) rate observable `QSSA.Mechanism.qssaRate M S`. -/
noncomputable def rightRate (S : ℝ) : ℝ :=
  B.M.qssaRate S

/-- 共享的未抑制 Michaelis–Menten 速率（中文）：`COMP.mmRate V K S`。

Shared uninhibited Michaelis–Menten rate `COMP.mmRate V K S`. -/
noncomputable def sharedMmRate (S : ℝ) : ℝ :=
  COMP.mmRate B.V B.K S

/-- 左侧表观最大速率（中文）：竞争性抑制的表观 `V_max`，即 `V`。

Left apparent maximum velocity: the competitive law's apparent `V_max`, `V`. -/
noncomputable def leftApparentVmax : ℝ :=
  COMP.apparentVmax B.V 1

/-- 左侧表观 Michaelis 常数（中文）：竞争性抑制的表观 `K_m = α·K`。

Left apparent Michaelis constant: the competitive law's apparent `K_m = α·K`. -/
noncomputable def leftApparentKm : ℝ :=
  COMP.apparentKm B.K B.alpha 1

/-- QSSA 侧解码 Michaelis 常数（中文）：把竞争性抑制卡片给出的表观 Michaelis
常数 `α·K` 作为 QSSA 闭式 `V_max·S/(K_m+S)` 的 `K_m` 参数。此定义只在参数层面
做映射，不声称 QSSA 机制的实际 `K_m` 等于 `α·K`（后者只在 `α = 1` 时成立）。

QSSA-side decoded Michaelis constant: the competitive card's apparent
Michaelis constant `α·K`, used as the `K_m` slot of the QSSA closed form
`V_max·S/(K_m+S)`.  This is a parameter-level map only; it does not claim that
the QSSA mechanism's own `K_m` equals `α·K`, which holds only at `α = 1`. -/
noncomputable def decodedKm : ℝ := B.alpha * B.K

end MatchedBridge

end ChemRelation
