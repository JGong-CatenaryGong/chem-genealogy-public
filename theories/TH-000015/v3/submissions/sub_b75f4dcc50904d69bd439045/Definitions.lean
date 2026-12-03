/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between TH-000015 (Competitive Inhibition, namespace `COMP`) and
  TH-000022 (Uncompetitive Inhibition, namespace `UNCOMP`).

  The two accepted card-level rate laws are

      competitive:     v_C(S) = V·S / (α_C·K + S)   = mmRate(V, α_C·K)(S),
      uncompetitive:   v_U(S) = V·S / (K + α_U·S)   = mmRate(V/α_U, K/α_U)(S).

  Both are one-parameter slices of the same mixed-inhibition parent law
  `V·S/(α·K + β·S)`: the competitive law is the `β = 1` slice and the
  uncompetitive law is the `α = 1` slice.  The two slices are different
  parametrizations of one and the same two-parameter family of substrate-rate
  curves, the Michaelis–Menten family; they are compared here on a matched
  parameter bridge.

  `MatchedParameterBridge` (bridge B1) records the *matched-parameter*
  comparison explicitly: one shared maximum-velocity parameter `V`
  (mol·L⁻¹·s⁻¹), one shared Michaelis constant `K` (mol·L⁻¹), one shared
  substrate variable `S` (mol·L⁻¹), and two positive dimensionless inhibition
  factors `αL` and `αR` belonging to the two cards.  Neither card asserts that
  the two inhibition factors are the same parameter; the relation theorems
  therefore treat them as independent.  The bridge is an explicit hypothesis
  of every comparison theorem, never an axiom.

  Symbol mapping / 符号映射:
  * `B.V` is the left `V` of `COMP.competitiveRate` and the right `V` of
    `UNCOMP.uncompetitiveRate` (the uninhibited maximum velocity);
  * `B.K` is the left `K` of `COMP.competitiveRate` and the right `K` of
    `UNCOMP.uncompetitiveRate` (the uninhibited Michaelis constant);
  * `B.αL` is the left inhibition factor, `B.αR` the right one;
  * the substrate argument `S` is shared; the rate observable is
    `leftRate B S` on the left and `rightRate B S` on the right;
  * the apparent parameters are `COMP.apparentVmax B.V 1` and
    `COMP.apparentKm B.K B.αL 1` on the left, `UNCOMP.apparentVmax B.V B.αR`
    and `UNCOMP.apparentKm B.K 1 B.αR` on the right.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- 匹配参数桥 B1（中文）：把左侧（竞争性抑制）与右侧（反竞争性抑制）
卡片级速率律放在同一个底物变量 `S`、同一个最大速率参数 `V`、同一个
Michaelis 常数 `K` 与同一个摩尔单位制下比较；两侧的抑制因子 `αL`、`αR`
是各自卡片的无量纲参数，本结构**不**假定二者相等，正性作为显式字段携带。

Matched-parameter bridge B1: the two card-level rate laws are compared on the
same substrate variable `S`, the same maximum-velocity parameter `V`, the same
Michaelis constant `K`, and one coherent molar unit system.  The inhibition
factors `αL` and `αR` are the two cards' own dimensionless parameters; this
structure does **not** assume them equal, and carries their positivity as
explicit fields. -/
structure MatchedParameterBridge where
  /-- 共享最大速率参数 `V`（mol·L⁻¹·s⁻¹）。Shared maximum-velocity parameter. -/
  V : ℝ
  /-- 共享 Michaelis 常数 `K`（mol·L⁻¹）。Shared Michaelis constant. -/
  K : ℝ
  /-- 左侧（竞争性）抑制因子 `αL`（无量纲）。Left (competitive) inhibition factor. -/
  αL : ℝ
  /-- 右侧（反竞争性）抑制因子 `αR`（无量纲）。Right (uncompetitive) inhibition factor. -/
  αR : ℝ
  /-- `V > 0`。`0 < V`. -/
  V_pos : 0 < V
  /-- `K > 0`。`0 < K`. -/
  K_pos : 0 < K
  /-- `αL > 0`。`0 < αL`. -/
  αL_pos : 0 < αL
  /-- `αR > 0`。`0 < αR`. -/
  αR_pos : 0 < αR

namespace MatchedParameterBridge

/-- 左侧（竞争性抑制）速率观测量（中文）：在桥参数处取
`COMP.competitiveRate V K S αL`。

Left (competitive-inhibition) rate observable: `COMP.competitiveRate V K S αL`
at the bridge parameters. -/
noncomputable def leftRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  COMP.competitiveRate B.V B.K S B.αL

/-- 右侧（反竞争性抑制）速率观测量（中文）：在桥参数处取
`UNCOMP.uncompetitiveRate V K S αR`。

Right (uncompetitive-inhibition) rate observable:
`UNCOMP.uncompetitiveRate V K S αR` at the bridge parameters. -/
noncomputable def rightRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  UNCOMP.uncompetitiveRate B.V B.K S B.αR

/-- 共享的未抑制 Michaelis–Menten 速率（中文）：两侧 `α = 1` 时的公共速率
`V·S/(K+S)`。

Shared uninhibited Michaelis–Menten rate: the common `α = 1` rate
`V·S/(K+S)` of both sides. -/
noncomputable def uninhibitedRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  COMP.mmRate B.V B.K S

/-- 左侧表观最大速率（中文）：竞争性抑制的表观 `V_max`，即 `V`。

Left apparent maximum velocity: the competitive law's apparent `V_max`, `V`. -/
noncomputable def leftApparentVmax (B : MatchedParameterBridge) : ℝ :=
  COMP.apparentVmax B.V 1

/-- 左侧表观 Michaelis 常数（中文）：竞争性抑制的表观 `K_m = αL·K`。

Left apparent Michaelis constant: the competitive law's apparent `K_m = αL·K`. -/
noncomputable def leftApparentKm (B : MatchedParameterBridge) : ℝ :=
  COMP.apparentKm B.K B.αL 1

/-- 右侧表观最大速率（中文）：反竞争性抑制的表观 `V_max = V/αR`。

Right apparent maximum velocity: the uncompetitive law's apparent
`V_max = V/αR`. -/
noncomputable def rightApparentVmax (B : MatchedParameterBridge) : ℝ :=
  UNCOMP.apparentVmax B.V B.αR

/-- 右侧表观 Michaelis 常数（中文）：反竞争性抑制的表观 `K_m = K/αR`。

Right apparent Michaelis constant: the uncompetitive law's apparent
`K_m = K/αR`. -/
noncomputable def rightApparentKm (B : MatchedParameterBridge) : ℝ :=
  UNCOMP.apparentKm B.K 1 B.αR

end MatchedParameterBridge

end ChemRelation
