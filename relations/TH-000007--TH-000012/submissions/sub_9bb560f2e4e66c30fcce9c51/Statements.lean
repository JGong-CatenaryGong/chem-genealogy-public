/-
  ChemRelation — statements of the relation exploration between TH-000007
  (Kramers Rate Theory) and TH-000012 (Smoluchowski Diffusion).

  Relation kind: `conditionalComposition`. The explicit candidate space is the
  model class of the two accepted interfaces plus the bridge data recorded in
  `Definitions.lean`:

  * left: any `Kramers.KramersModel` (six positive parameters; the two rate
    formulas are the accepted definitions) with the high-friction condition
    `ω_b < γ`;
  * right: any nonzero `D`, `β > 0`, differentiable `p > 0` and differentiable
    `V`, with the accepted local current identity;
  * bridge B1: a marked point `x_b` with `V(x_b) = E_b` (the Smoluchowski
    potential realises the Kramers barrier height);
  * bridge B2: a single shared inverse thermal energy `β` (the same field
    `M.beta` is used on both sides, so no extra hypothesis is needed).

  Main result `ChemRelation.Result`: under B1–B2 and `ω_b < γ`, and with
  `p := Smoluchowski.boltzmannDensity M.beta V` the right-endpoint density
  attached to the bridge,

  * `k_H < k_TST` holds (the accepted left theorem, transported through the
    bridge);
  * both Kramers rates factor through the *same* right-endpoint density value
    `p(x_b)`: `k_H = (ω₀ω_b/(2πγ))·p(x_b)`, `k_TST = (ω₀/(2π))·p(x_b)`;
  * `p(x_b) > 0`, `J(x_b) = 0` and `p'(x_b)+βp(x_b)V'(x_b) = 0`, so the right
    interface certifies that the shared factor is a detailed-balance density;
  * the shared factor cancels: `k_H/k_TST = ω_b/γ` exactly, and the ordering is
    equivalent to the prefactor inequality.

  Boundary results (in `Proofs` and below) show that neither naive implication
  holds, which is why the verdict is a conditional composition rather than an
  equivalence or a reduction:

  * right-to-left fails: `detailedBalance_not_implying_ordering` — at the same
    barrier point the right-endpoint zero current holds for `ω_b > γ` too,
    where the left strict comparison is false;
  * left-to-right fails: the left ordering does not force a zero current for an
    arbitrary positive density (`Examples.leftOrdering_nonzero_current`, where
    `p = exp` gives `J(x_b) = -2 ≠ 0` at the very same bridge point).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs

namespace ChemRelation

/-- 主结果声明（中文）：桥数据 `B` 在 Kramers 高摩擦条件 `ω_b < γ` 下给出的
全部关系内容，逐项命名以便审查。

Primary result statement: everything the bridge data `B` yields under the
Kramers high-friction condition `ω_b < γ`, with one named field per claim. -/
structure ResultStatement (B : BarrierBridge) : Prop where
  /-- 左端严格比较（中文）：`k_H < k_TST`。
  Left-endpoint strict comparison: `k_H < k_TST`. -/
  strict_ordering : Kramers.highFrictionRate B.M < Kramers.tstPlateau B.M
  /-- `k_H` 通过右端密度分解（中文）：`k_H = (ω₀ω_b/(2πγ))·p(x_b)`。
  `k_H` factorises through the right-endpoint density:
  `k_H = (ω₀ω_b/(2πγ))·p(x_b)`. -/
  highFrictionRate_factorisation :
    Kramers.highFrictionRate B.M =
      (B.M.omega0 * B.M.omegab / (2 * Real.pi * B.M.gamma)) * B.density B.xb
  /-- `k_TST` 通过同一密度分解（中文）：`k_TST = (ω₀/(2π))·p(x_b)`。
  `k_TST` factorises through the same density:
  `k_TST = (ω₀/(2π))·p(x_b)`. -/
  tstPlateau_factorisation :
    Kramers.tstPlateau B.M =
      (B.M.omega0 / (2 * Real.pi)) * B.density B.xb
  /-- 右端零电流（中文）：`J(x_b) = 0`。
  Right-endpoint zero current: `J(x_b) = 0`. -/
  barrier_zero_current :
    Smoluchowski.current B.D B.M.beta B.density B.V B.xb = 0
  /-- 右端局部细致平衡（中文）：`p'(x_b)+βp(x_b)V'(x_b) = 0`。
  Right-endpoint local detailed balance: `p'(x_b)+βp(x_b)V'(x_b) = 0`. -/
  barrier_detailedBalance :
    Smoluchowski.localDetailedBalance B.M.beta B.density B.V B.xb
  /-- 共享因子严格为正（中文）：`0 < p(x_b)`。
  The shared factor is strictly positive: `0 < p(x_b)`. -/
  density_pos_at_barrier : 0 < B.density B.xb
  /-- 共享因子约去后的精确速率比（中文）：`k_H/k_TST = κ = ω_b/γ`。
  Exact rate ratio after cancellation: `k_H/k_TST = κ = ω_b/γ`. -/
  ratio_eq_transmission_coeff :
    Kramers.highFrictionRate B.M / Kramers.tstPlateau B.M =
      Kramers.transmission B.M
  /-- 序关系等价于前因子不等式（中文）：密度因子只是正公共乘子。
  The ordering is equivalent to the prefactor inequality: the density factor
  is only a positive common multiplier. -/
  ordering_iff_prefactor :
    Kramers.highFrictionRate B.M < Kramers.tstPlateau B.M ↔
      B.M.omega0 * B.M.omegab / (2 * Real.pi * B.M.gamma) <
        B.M.omega0 / (2 * Real.pi)
  /-- 速率比的显式值（中文）：`k_H/k_TST = ω_b/γ`，不含 `β`、`E_b`。
  Explicit rate ratio: `k_H/k_TST = ω_b/γ`, free of `β` and `E_b`. -/
  ratio_explicit :
    Kramers.highFrictionRate B.M / Kramers.tstPlateau B.M =
      B.M.omegab / B.M.gamma

/-- 条件组合主定理（中文）：设 `B` 为任一桥数据（Kramers 模型、可微外势 `V`、
标定点 `x_b`、非零 `D`，满足桥前提 `V(x_b)=E_b`，并共享同一 `β`），且
Kramers 高摩擦条件 `ω_b < γ` 成立。则 `ResultStatement B` 的全部内容成立：
左端严格比较、两条速率的右端密度分解、右端零电流与局部细致平衡、共享因子的
严格正性、精确速率比 `k_H/k_TST = ω_b/γ`、以及序关系与前因子不等式的等价。

Primary conditional-composition theorem: for any bridge data `B` (a Kramers
model, a differentiable potential `V`, a marked point `x_b`, a nonzero `D`,
satisfying the bridge premise `V(x_b)=E_b` and sharing the single `β`), if the
Kramers high-friction condition `ω_b < γ` holds, then every field of
`ResultStatement B` holds: the left strict comparison, the right-endpoint
factorisation of both rates, the right-endpoint zero current and local
detailed balance, strict positivity of the shared factor, the exact ratio
`k_H/k_TST = ω_b/γ`, and the equivalence of the ordering with the prefactor
inequality. -/
theorem Result (B : BarrierBridge) (hregime : B.M.omegab < B.M.gamma) :
    ResultStatement B where
  strict_ordering := barrier_highFriction_strict B hregime
  highFrictionRate_factorisation := highFrictionRate_eq_prefactor_mul_density B
  tstPlateau_factorisation := tstPlateau_eq_prefactor_mul_density B
  barrier_zero_current := barrier_current_zero B
  barrier_detailedBalance := barrier_localDetailedBalance B
  density_pos_at_barrier := B.density_pos B.xb
  ratio_eq_transmission_coeff := ratio_eq_transmission B
  ordering_iff_prefactor := ordering_iff_prefactor B
  ratio_explicit := ratio_eq_omegab_div_gamma B

/-- 条件组合的充要条件（中文）：在任一桥数据下，Kramers 严格比较成立当且仅当
`ω_b < γ`；桥前提本身不比高摩擦条件更强，也不更弱。

Exact condition of the composition: for any bridge data, the Kramers strict
comparison holds iff `ω_b < γ`; the bridge premise is neither stronger nor
weaker than the high-friction condition. -/
theorem Result_iff_regime (B : BarrierBridge) :
    Kramers.highFrictionRate B.M < Kramers.tstPlateau B.M ↔
      B.M.omegab < B.M.gamma :=
  Kramers.rate_lt_tst_iff B.M

namespace Examples

/-- 高摩擦区桥数据（中文）：左端取已接受 Kramers 工件的具体实例
`Kramers.Examples.demo`（m=1、γ=3、ω₀=2、ω_b=1、E_b=1、β=1），右端取
`D=1`、外势 `V(y)=1+y`、标定点 `x_b=0`，于是 `V(0)=1=E_b`，桥前提成立。

High-friction bridge data: the left endpoint is the accepted Kramers
artifact's concrete instance `Kramers.Examples.demo` (m=1, γ=3, ω₀=2, ω_b=1,
E_b=1, β=1); the right endpoint is `D=1`, potential `V(y)=1+y`, marked point
`x_b=0`, so `V(0)=1=E_b` and the bridge premise holds. -/
def demoBridge : BarrierBridge where
  M := Kramers.Examples.demo
  V := fun y => 1 + y
  xb := 0
  D := 1
  D_ne := one_ne_zero
  V_diff := by fun_prop
  barrierHeight := by
    show (1 : ℝ) + 0 = Kramers.Examples.demo.Eb
    norm_num [Kramers.Examples.demo]

/-- 该桥数据满足高摩擦条件（中文）：`0 < ω_b < γ`，即主定理的假设可满足。

The bridge data satisfy the high-friction condition: `0 < ω_b < γ`, so the
primary theorem's hypothesis is satisfiable. -/
theorem demoBridge_regime : demoBridge.M.omegab < demoBridge.M.gamma := by
  show (1 : ℝ) < 3
  norm_num

/-- 非空具体见证（中文）：主定理在 `demoBridge` 上实例化，得到
`ResultStatement demoBridge`，即左端严格比较与右端零电流、局部细致平衡同时
成立。前提可满足、结论非空。

Concrete nonempty witness: the primary theorem instantiated on `demoBridge`
yields `ResultStatement demoBridge`, i.e. the left strict comparison together
with the right-endpoint zero current and local detailed balance. The
hypotheses are satisfiable and the conclusion is nonvacuous. -/
theorem demo_Result : ResultStatement demoBridge :=
  Result demoBridge demoBridge_regime

/-- 实例上的严格压低（中文）：`k_H < k_TST`。

Strict suppression on the instance: `k_H < k_TST`. -/
theorem demo_strict :
    Kramers.highFrictionRate demoBridge.M < Kramers.tstPlateau demoBridge.M :=
  demo_Result.strict_ordering

/-- 实例上的精确速率比（中文）：`k_H/k_TST = 1/3`，恰为 `ω_b/γ`，不含
`β`、`E_b` 或右端数据。

Exact rate ratio on the instance: `k_H/k_TST = 1/3`, exactly `ω_b/γ`, with no
`β`, `E_b` or right-endpoint data. -/
theorem demo_ratio_value :
    Kramers.highFrictionRate demoBridge.M / Kramers.tstPlateau demoBridge.M = 1 / 3 := by
  rw [ratio_eq_omegab_div_gamma]
  show (1 : ℝ) / 3 = 1 / 3
  norm_num

/-- 实例上的共享因子取值（中文）：`p(x_b) = exp(−1)`，即两条速率共用的
Boltzmann 因子。

The shared factor's value on the instance: `p(x_b) = exp(−1)`, the Boltzmann
factor shared by both rates. -/
theorem demo_density_value :
    demoBridge.density demoBridge.xb = Real.exp (-1) := by
  rw [BarrierBridge.density_eq_expFactor]
  norm_num [demoBridge, Kramers.Examples.demo]

/-- 实例上的右端零电流（中文）：`J(x_b) = 0`，由右端已接受定理给出。

Right-endpoint zero current on the instance: `J(x_b) = 0`, supplied by the
accepted right-endpoint theorem. -/
theorem demo_current_zero :
    Smoluchowski.current demoBridge.D demoBridge.M.beta demoBridge.density
      demoBridge.V demoBridge.xb = 0 :=
  demo_Result.barrier_zero_current

/-- 超阻尼桥数据（中文）：左端取 `γ=1`、`ω_b=3` 的 Kramers 模型（其余参数
同 `demo`），右端与 `demoBridge` 相同（`D=1`、`V(y)=1+y`、`x_b=0`），因此
`V(0)=1=E_b`，桥前提仍成立，但 `ω_b > γ` 落在高摩擦区之外。

Overdamped-regime bridge data: the left endpoint is the Kramers model with
`γ=1`, `ω_b=3` (other parameters as in `demo`); the right endpoint is the same
as in `demoBridge` (`D=1`, `V(y)=1+y`, `x_b=0`), so `V(0)=1=E_b` and the
bridge premise still holds, but `ω_b > γ` lies outside the high-friction
regime. -/
def aboveModel : Kramers.KramersModel where
  m := 1
  gamma := 1
  omega0 := 2
  omegab := 3
  Eb := 1
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- 超阻尼桥数据（中文，续）：把 `aboveModel` 装入 `BarrierBridge`。

Overdamped bridge data (continued): `aboveModel` packaged as a
`BarrierBridge`. -/
def aboveBridge : BarrierBridge where
  M := aboveModel
  V := fun y => 1 + y
  xb := 0
  D := 1
  D_ne := one_ne_zero
  V_diff := by fun_prop
  barrierHeight := by
    show (1 : ℝ) + 0 = aboveModel.Eb
    norm_num [aboveModel]

/-- 边界见证（中文）：在 `aboveBridge` 上右端零电流与局部细致平衡仍然成立，
但左端严格比较失败。这说明「右端局部细致平衡 ⇒ 左端严格压低」不成立，
也说明主定理的高摩擦假设是本质的。

Boundary witness: on `aboveBridge` the right-endpoint zero current and local
detailed balance still hold, but the left strict comparison fails. Hence
"right local detailed balance ⇒ left strict suppression" is false, and the
high-friction hypothesis of the primary theorem is essential. -/
theorem above_detailedBalance_no_ordering :
    Smoluchowski.current aboveBridge.D aboveBridge.M.beta aboveBridge.density
        aboveBridge.V aboveBridge.xb = 0 ∧
      Smoluchowski.localDetailedBalance aboveBridge.M.beta aboveBridge.density
        aboveBridge.V aboveBridge.xb ∧
      ¬ (Kramers.highFrictionRate aboveBridge.M <
          Kramers.tstPlateau aboveBridge.M) := by
  refine ⟨barrier_current_zero aboveBridge,
    barrier_localDetailedBalance aboveBridge, ?_⟩
  rw [Kramers.rate_lt_tst_iff]
  show ¬ ((3 : ℝ) < 1)
  norm_num

/-- 反方向边界见证之一（中文）：同一桥点 `x_b=0`、同一 `D=1`、`β=1`、
`V(y)=1+y` 下，密度 `p=exp` 的 Smoluchowski 电流为 `−2`。

First boundary witness in the opposite direction: at the same bridge point
`x_b=0`, the same `D=1`, `β=1`, `V(y)=1+y`, the density `p=exp` carries the
Smoluchowski current `−2`. -/
theorem demo_exp_current :
    Smoluchowski.current demoBridge.D demoBridge.M.beta Real.exp demoBridge.V
      demoBridge.xb = -2 := by
  have hD : demoBridge.D = 1 := rfl
  have hb : demoBridge.M.beta = 1 := rfl
  have hx : demoBridge.xb = 0 := rfl
  have hV : demoBridge.V = (fun y : ℝ => 1 + y) := rfl
  rw [Smoluchowski.current_eq_smoluchowski, hD, hb, hx, hV]
  norm_num [Real.deriv_exp, deriv_const_add_id]

/-- 反方向边界见证之二（中文）：该电流非零，故左端序关系不蕴含任意正密度的
零电流；右端的零电流性质只对 Boltzmann 密度成立。

Second boundary witness in the opposite direction: that current is nonzero, so
the left ordering does not imply a zero current for every positive density;
the right-endpoint zero-current property holds only for the Boltzmann
density. -/
theorem demo_exp_current_ne_zero :
    Smoluchowski.current demoBridge.D demoBridge.M.beta Real.exp demoBridge.V
      demoBridge.xb ≠ 0 := by
  rw [demo_exp_current]
  norm_num

/-- 反方向边界见证（中文汇总）：同一桥点上左端严格比较成立，而密度 `p=exp`
（严格正、处处可微）的 Smoluchowski 电流为 `−2 ≠ 0`。因此「左端序关系 ⇒
任意正密度的零电流」不成立。

Boundary witness in the opposite direction (summary): at the same bridge point
the left strict comparison holds, while the strictly positive, everywhere
differentiable density `p=exp` has Smoluchowski current `−2 ≠ 0`. Hence "left
ordering ⇒ zero current for every positive density" fails. -/
theorem leftOrdering_nonzero_current :
    Kramers.highFrictionRate demoBridge.M < Kramers.tstPlateau demoBridge.M ∧
      (∀ y, 0 < Real.exp y) ∧
      Differentiable ℝ Real.exp ∧
      Smoluchowski.current demoBridge.D demoBridge.M.beta Real.exp
        demoBridge.V demoBridge.xb = -2 ∧
      Smoluchowski.current demoBridge.D demoBridge.M.beta Real.exp
        demoBridge.V demoBridge.xb ≠ 0 :=
  ⟨demo_strict, fun y => Real.exp_pos y, Real.differentiable_exp,
    demo_exp_current, demo_exp_current_ne_zero⟩

end Examples

end ChemRelation
