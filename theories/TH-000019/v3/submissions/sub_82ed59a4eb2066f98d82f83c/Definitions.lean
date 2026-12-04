/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between TH-000019 (Noncompetitive Inhibition, namespace `NCOMP`) and
  TH-000022 (Uncompetitive Inhibition, namespace `UNCOMP`).

  The two accepted card-level rate laws are

      noncompetitive:   v_N(S) = (V/α_N)·S / (K + S)
                              = mmRate(V/α_N, K)(S),
      uncompetitive:    v_U(S) = V·S / (K + α_U·S)
                              = mmRate(V/α_U, K/α_U)(S).

  Both are slices of the same mixed-inhibition parent law
  `V·S/(α·K + β·S)`: the noncompetitive law is the diagonal slice `β = α`
  (equivalently `mixedRate V K S α α`), while the uncompetitive law is the
  slice `α = 1`, `β = α` (`mixedRate V K S 1 α`).  Each law is a
  reparametrization of the two-parameter Michaelis–Menten family, but the two
  laws are different functions at the same nominal parameters.

  `MatchedParameterBridge` (bridge B1) records the *matched-parameter*
  comparison explicitly: one shared uninhibited maximum-velocity parameter `V`
  (mol·L⁻¹·s⁻¹), one shared uninhibited Michaelis constant `K` (mol·L⁻¹), one
  shared substrate variable `S` (mol·L⁻¹), and two positive dimensionless
  inhibition factors `αN` and `αU` belonging to the two cards.  Neither card
  asserts that the two inhibition factors are the same parameter; the relation
  theorems therefore treat them as independent.  The bridge is an explicit
  hypothesis of every comparison theorem, never an axiom.

  Symbol mapping / 符号映射:
  * `B.V` is the left `V` of `NCOMP.noncompetitiveRate` and the right `V` of
    `UNCOMP.uncompetitiveRate` (the uninhibited maximum velocity);
  * `B.K` is the left `K` of `NCOMP.noncompetitiveRate` and the right `K` of
    `UNCOMP.uncompetitiveRate` (the uninhibited Michaelis constant);
  * `B.αN` is the left (noncompetitive) inhibition factor, `B.αU` the right
    (uncompetitive) one;
  * the substrate argument `S` is shared; the rate observable is
    `leftRate B S` on the left and `rightRate B S` on the right;
  * the apparent parameters are `NCOMP.apparentVmax B.V B.αN` and
    `NCOMP.apparentKm B.K B.αN B.αN` on the left, `UNCOMP.apparentVmax B.V B.αU`
    and `UNCOMP.apparentKm B.K 1 B.αU` on the right.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- 匹配参数桥 B1（中文）：把左侧（非竞争性抑制）与右侧（反竞争性抑制）
卡片级速率律放在同一个底物变量 `S`、同一个未抑制最大速率参数 `V`、同一个
未抑制 Michaelis 常数 `K` 与同一个摩尔单位制下比较；两侧的抑制因子 `αN`、`αU`
是各自卡片的无量纲参数，本结构**不**假定二者相等，正性作为显式字段携带。

Matched-parameter bridge B1: the two card-level rate laws are compared on the
same substrate variable `S`, the same uninhibited maximum-velocity parameter
`V`, the same uninhibited Michaelis constant `K`, and one coherent molar unit
system.  The inhibition factors `αN` and `αU` are the two cards' own
dimensionless parameters; this structure does **not** assume them equal, and
carries their positivity as explicit fields. -/
structure MatchedParameterBridge where
  /-- 共享未抑制最大速率参数 `V`（mol·L⁻¹·s⁻¹）。Shared uninhibited maximum-velocity parameter. -/
  V : ℝ
  /-- 共享未抑制 Michaelis 常数 `K`（mol·L⁻¹）。Shared uninhibited Michaelis constant. -/
  K : ℝ
  /-- 左侧（非竞争性）抑制因子 `αN`（无量纲）。Left (noncompetitive) inhibition factor. -/
  αN : ℝ
  /-- 右侧（反竞争性）抑制因子 `αU`（无量纲）。Right (uncompetitive) inhibition factor. -/
  αU : ℝ
  /-- `V > 0`。`0 < V`. -/
  V_pos : 0 < V
  /-- `K > 0`。`0 < K`. -/
  K_pos : 0 < K
  /-- `αN > 0`。`0 < αN`. -/
  αN_pos : 0 < αN
  /-- `αU > 0`。`0 < αU`. -/
  αU_pos : 0 < αU

namespace MatchedParameterBridge

/-- 左侧（非竞争性抑制）速率观测量（中文）：在桥参数处取
`NCOMP.noncompetitiveRate V K S αN`。

Left (noncompetitive-inhibition) rate observable:
`NCOMP.noncompetitiveRate V K S αN` at the bridge parameters. -/
noncomputable def leftRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  NCOMP.noncompetitiveRate B.V B.K S B.αN

/-- 右侧（反竞争性抑制）速率观测量（中文）：在桥参数处取
`UNCOMP.uncompetitiveRate V K S αU`。

Right (uncompetitive-inhibition) rate observable:
`UNCOMP.uncompetitiveRate V K S αU` at the bridge parameters. -/
noncomputable def rightRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  UNCOMP.uncompetitiveRate B.V B.K S B.αU

/-- 共享的未抑制 Michaelis–Menten 速率（中文）：两侧 `α = 1` 时的公共速率
`V·S/(K+S)`。

Shared uninhibited Michaelis–Menten rate: the common `α = 1` rate
`V·S/(K+S)` of both sides. -/
noncomputable def uninhibitedRate (B : MatchedParameterBridge) (S : ℝ) : ℝ :=
  NCOMP.mmRate B.V B.K S

/-- 左侧表观最大速率（中文）：非竞争性抑制的表观 `V_max = V/αN`。

Left apparent maximum velocity: the noncompetitive law's apparent
`V_max = V/αN`. -/
noncomputable def leftApparentVmax (B : MatchedParameterBridge) : ℝ :=
  NCOMP.apparentVmax B.V B.αN

/-- 左侧表观 Michaelis 常数（中文）：非竞争性抑制的表观 `K_m = K`，与 `αN`
无关（对角线 `β = αN` 处 `apparentKm K αN αN = K`）。

Left apparent Michaelis constant: the noncompetitive law's apparent `K_m = K`,
independent of `αN` (on the diagonal `β = αN`, `apparentKm K αN αN = K`). -/
noncomputable def leftApparentKm (B : MatchedParameterBridge) : ℝ :=
  NCOMP.apparentKm B.K B.αN B.αN

/-- 右侧表观最大速率（中文）：反竞争性抑制的表观 `V_max = V/αU`。

Right apparent maximum velocity: the uncompetitive law's apparent
`V_max = V/αU`. -/
noncomputable def rightApparentVmax (B : MatchedParameterBridge) : ℝ :=
  UNCOMP.apparentVmax B.V B.αU

/-- 右侧表观 Michaelis 常数（中文）：反竞争性抑制的表观 `K_m = K/αU`。

Right apparent Michaelis constant: the uncompetitive law's apparent
`K_m = K/αU`. -/
noncomputable def rightApparentKm (B : MatchedParameterBridge) : ℝ :=
  UNCOMP.apparentKm B.K 1 B.αU

end MatchedParameterBridge

/-- 左侧纯非竞争速率函数族（中文）：所有正参数 `(V,K,α)` 给出的稳态速率
函数 `S ↦ (V/α)·S/(K+S)` 构成的函数族（在实数上全定义；物理读法只取
`S ≥ 0`）。

Left pure-noncompetitive rate-law family: the family of steady-state rate
functions `S ↦ (V/α)·S/(K+S)` generated by all positive parameters
`(V,K,α)` (total functions on the reals; only their restriction to `S ≥ 0`
carries the physical reading). -/
def ncompRateLawFamily : Set (ℝ → ℝ) :=
  {f | ∃ V K α : ℝ, 0 < V ∧ 0 < K ∧ 0 < α ∧
      f = fun S => NCOMP.noncompetitiveRate V K S α}

/-- 右侧反竞争速率函数族（中文）：所有正参数 `(V,K,α)` 给出的稳态速率
函数 `S ↦ V·S/(K+α·S)` 构成的函数族。

Right uncompetitive rate-law family: the family of steady-state rate functions
`S ↦ V·S/(K+α·S)` generated by all positive parameters `(V,K,α)`. -/
def uncompRateLawFamily : Set (ℝ → ℝ) :=
  {f | ∃ V K α : ℝ, 0 < V ∧ 0 < K ∧ 0 < α ∧
      f = fun S => UNCOMP.uncompetitiveRate V K S α}

/-- 公共 Michaelis–Menten 速率函数族（中文）：所有正参数 `(A,B)` 给出的
`S ↦ A·S/(B+S)`；这是两侧速率律经参数重写后的共同函数族。

Common Michaelis–Menten rate-law family: all functions `S ↦ A·S/(B+S)` with
positive `(A,B)`; this is the family both card laws reduce to after a
parameter rewrite. -/
def mmRateLawFamily : Set (ℝ → ℝ) :=
  {f | ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ f = fun S => NCOMP.mmRate A B S}

/-- 规范实现机制（中文）：对任意正的 `Vm`、`Km`，构造一个反竞争快速平衡
机制，使 `Vmax = Vm`、`Ks = Km`、`I = 0`（故 `alpha = 1`）。底物结合取
`kForward = Km`、`kReverse = 1`，故 `K_eq = Ks = Km`；抑制剂结合取
`kForward = kReverse = 1`。该机制把任意正的非竞争律参数对
`(V/α, K)` 实现为一个真实的反竞争机制，因此 `law_realization` 中的
机制方向总是可满足的。

Canonical realizing mechanism: for any positive `Vm` and `Km`, construct an
uncompetitive rapid-equilibrium mechanism with `Vmax = Vm`, `Ks = Km` and
`I = 0` (hence `alpha = 1`).  Substrate binding takes `kForward = Km`,
`kReverse = 1`, so `K_eq = Ks = Km`; inhibitor binding takes
`kForward = kReverse = 1`.  This realises every positive noncompetitive
parameter pair `(V/α, K)` as an actual uncompetitive mechanism, so the
mechanism direction of `law_realization` is always satisfiable. -/
noncomputable def realizedMechanism (Vm Km : ℝ) (hVm : 0 < Vm) (hKm : 0 < Km) :
    UNCOMP.RapidEquilibrium where
  substrateBinding :=
    { kForward := Km
      kReverse := 1
      kForward_pos := hKm
      kReverse_pos := one_pos }
  inhibitorBinding :=
    { kForward := 1
      kReverse := 1
      kForward_pos := one_pos
      kReverse_pos := one_pos }
  Vmax := Vm
  Vmax_pos := hVm
  I := 0
  I_nonneg := le_refl 0

end ChemRelation
