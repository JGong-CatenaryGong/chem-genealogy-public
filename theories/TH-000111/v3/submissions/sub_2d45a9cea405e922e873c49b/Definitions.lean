/-
  TH-000111 — Carnot Theorem and Reversible Efficiency
  Definitions module.

  The theory card models a heat engine that runs a *cycle* while exchanging heat
  only with two thermal reservoirs held at fixed absolute temperatures
  `T_h > T_c > 0`.  The engine is described by the heat `Q_h` absorbed from the
  hot reservoir, the heat `Q_c` rejected to the cold reservoir, and the net work
  `W` delivered, all per cycle.

  This module fixes that model class and the bookkeeping quantities.

  * `Reservoirs` bundles the two fixed reservoir temperatures together with
    `0 < T_c` and `T_c < T_h`.  `T_h > 0` is *derived*, not assumed.
  * `Engine r` bundles a cycle over the reservoirs `r`: the two heat exchanges
    and the net work, subject to the first law `W = Q_h - Q_c` (a cycle returns
    the working substance to its initial state, so its internal energy change is
    zero).
  * `eff` is the thermal efficiency `η = W / Q_h`, `carnotEff` is
    `η_C = 1 - T_c / T_h`, `heatRatio` is `Q_c / Q_h`, `clausius` is the
    Clausius combination `Q_h / T_h - Q_c / T_c`, and `entropyProduction` is
    `σ = Q_c / T_c - Q_h / T_h = -clausius`.
  * `Admissible` (second law, entropy form `σ ≥ 0`), `Reversible` (`σ = 0`),
    `Irreversible` (`σ > 0`), `IsSingleReservoir` (no heat exchange with the cold
    reservoir, i.e. Kelvin–Planck setting) and `OperationallyReversible` (the
    cycle and its time reverse are both admissible).
  * The algebraic operations on cycles used by the textbook composite-engine
    argument: `reverse`, `composite`, `scale`, the reversible reference device
    `carnotReference`, and `absorbingComposite`, which couples the engine to the
    reversed reversible device so that the composite exchanges no heat with the
    cold reservoir.
  * Two `ChemLean.Kernel.QuantityConvention` records, and a bridge from the
    shared kernel `ThermoState` to `Reservoirs`.

  理论卡 TH-000111 —— Carnot 定理与可逆热机效率，定义模块。

  理论卡把热机模型化为：在两个温度固定为 `T_h > T_c > 0` 的热源之间运行循环，
  只与这两个热源交换热量。热机由每个循环从高温热源吸收的热量 `Q_h`、向低温热源
  放出的热量 `Q_c` 与净输出功 `W` 描述。

  本模块固定该模型类与记账量。

  * `Reservoirs` 打包两个固定热源温度以及 `0 < T_c`、`T_c < T_h`；`T_h > 0` 是
    导出结论而非假设。
  * `Engine r` 打包热源 `r` 上的一个循环：两次热交换与净功，并满足第一定律
    `W = Q_h - Q_c`（循环回到初态，工质内能变化为零）。
  * `eff` 为热机效率 `η = W / Q_h`，`carnotEff` 为 `η_C = 1 - T_c / T_h`，
    `heatRatio` 为 `Q_c / Q_h`，`clausius` 为 Clausius 组合
    `Q_h / T_h - Q_c / T_c`，`entropyProduction` 为
    `σ = Q_c / T_c - Q_h / T_h = -clausius`。
  * `Admissible`（第二定律的熵形式 `σ ≥ 0`）、`Reversible`（`σ = 0`）、
    `Irreversible`（`σ > 0`）、`IsSingleReservoir`（不与低温热源交换热量，即
    Kelvin–Planck 情形）与 `OperationallyReversible`（循环与其时间反演均被允许）。
  * 教科书“复合热机”论证所需的循环代数运算：`reverse`、`composite`、`scale`、
    可逆参考器件 `carnotReference`，以及把热机与反向可逆器件耦合、使复合热机不与
    低温热源交换热量的 `absorbingComposite`。
  * 两个 `ChemLean.Kernel.QuantityConvention` 记录，以及从共享 kernel 的
    `ThermoState` 到 `Reservoirs` 的桥接。
-/
import ChemLean.Kernel.Thermo
import ChemLean.Kernel.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Carnot

open ChemLean.Kernel

/-! ### The two fixed reservoirs -/

/-- The two thermal reservoirs of the card, held at fixed absolute temperatures
`T_c < T_h` with `T_c > 0`.  The model class of the card ("two thermal
reservoirs") fixes exactly these two temperatures; no other reservoir occurs.

理论卡的两个恒温热源，绝对温度固定为 `T_c < T_h` 且 `T_c > 0`。理论卡的模型类
（“两个热源”）只固定这两个温度，不存在其他热源。 -/
structure Reservoirs where
  /-- Absolute temperature of the hot reservoir, in kelvin. -/
  Th : ℝ
  /-- Absolute temperature of the cold reservoir, in kelvin. -/
  Tc : ℝ
  /-- The cold reservoir is at a positive absolute temperature. -/
  Tc_pos : 0 < Tc
  /-- The hot reservoir is hotter than the cold one (`T_h > T_c`). -/
  Tc_lt_Th : Tc < Th

namespace Reservoirs

/-- `T_h > 0` is a consequence of `0 < T_c < T_h`, not a separate assumption.

`T_h > 0` 由 `0 < T_c < T_h` 导出，不是独立假设。 -/
theorem Th_pos (r : Reservoirs) : 0 < r.Th := lt_trans r.Tc_pos r.Tc_lt_Th

/-- The hot temperature is nonzero. -/
theorem Th_ne_zero (r : Reservoirs) : r.Th ≠ 0 := ne_of_gt r.Th_pos

/-- The cold temperature is nonzero. -/
theorem Tc_ne_zero (r : Reservoirs) : r.Tc ≠ 0 := ne_of_gt r.Tc_pos

/-- Projection of the ordering field. -/
theorem Tc_lt_Th' (r : Reservoirs) : r.Tc < r.Th := r.Tc_lt_Th

/-- Projection of the positivity field. -/
theorem Tc_pos' (r : Reservoirs) : 0 < r.Tc := r.Tc_pos

/-- The temperature ratio `T_c / T_h` lies in `(0, 1)`. -/
theorem Tc_div_Th_lt_one (r : Reservoirs) : r.Tc / r.Th < 1 := by
  rw [div_lt_one r.Th_pos]
  exact r.Tc_lt_Th

/-- The temperature ratio is positive. -/
theorem Tc_div_Th_pos (r : Reservoirs) : 0 < r.Tc / r.Th :=
  div_pos r.Tc_pos r.Th_pos

/-- Bridge from the shared kernel: two `ThermoState`s whose temperatures are
ordered give a reservoir pair.  This is the only place where the kernel
thermodynamic state is used; the reservoirs themselves are the kernel's
temperature coordinates.

与共享 kernel 的桥接：两个温度满足序关系的 `ThermoState` 给出一个热源对。这是
kernel 热力学态的唯一使用点；热源本身即 kernel 的温度坐标。 -/
def ofThermoStates (h c : ThermoState) (hlt : c.T < h.T) : Reservoirs where
  Th := h.T
  Tc := c.T
  Tc_pos := c.T_pos
  Tc_lt_Th := hlt

@[simp]
theorem ofThermoStates_Th (h c : ThermoState) (hlt : c.T < h.T) :
    (ofThermoStates h c hlt).Th = h.T := rfl

@[simp]
theorem ofThermoStates_Tc (h c : ThermoState) (hlt : c.T < h.T) :
    (ofThermoStates h c hlt).Tc = c.T := rfl

end Reservoirs

/-! ### Cyclic engines over two reservoirs -/

/-- A cyclic heat engine over the reservoirs `r`: per cycle it absorbs `Q_h`
from the hot reservoir, rejects `Q_c` to the cold reservoir, and delivers net
work `W`.  The first law for a cycle is the field `energy_balance`: the cycle
returns the working substance to its initial state, so no internal-energy term
survives and `W = Q_h - Q_c`.

The sign conventions are those of the card: `Q_h > 0` for a forward engine, and
`Q_c ≥ 0` means heat is rejected to the cold reservoir.  The record itself does
not force signs, so that time reversal (`reverse`) and superposition
(`composite`) of cycles stay inside the same type.

热源 `r` 上的循环热机：每个循环从高温热源吸收 `Q_h`，向低温热源放出 `Q_c`，
输出净功 `W`。循环的第一定律即字段 `energy_balance`：循环回到初态，工质内能项
消失，故 `W = Q_h - Q_c`。

符号约定与理论卡一致：正向运行取 `Q_h > 0`；`Q_c ≥ 0` 表示向低温热源放热。记录
本身不强制符号，以便时间反演（`reverse`）与叠加（`composite`）仍落在同一类型中。 -/
structure Engine (r : Reservoirs) where
  /-- Heat absorbed from the hot reservoir per cycle. -/
  Qh : ℝ
  /-- Heat rejected to the cold reservoir per cycle. -/
  Qc : ℝ
  /-- Net work delivered per cycle. -/
  W : ℝ
  /-- First law for a cycle: `W = Q_h - Q_c`. -/
  energy_balance : W = Qh - Qc

namespace Engine

/-- Unpacking theorem for the first-law field: the net work of a cycle is the
difference of the two heat exchanges.

第一定律字段的解包定理：循环净功等于两次热交换之差。 -/
theorem work_eq_heat_difference {r : Reservoirs} (e : Engine r) : e.W = e.Qh - e.Qc :=
  e.energy_balance

end Engine

/-! ### Bookkeeping quantities -/

/-- Thermal efficiency of a cycle, `η = W / Q_h`.

循环的热机效率 `η = W / Q_h`。 -/
noncomputable def eff {r : Reservoirs} (e : Engine r) : ℝ := e.W / e.Qh

/-- Carnot efficiency of the two reservoirs, `η_C = 1 - T_c / T_h`.

两个热源的 Carnot 效率 `η_C = 1 - T_c / T_h`。 -/
noncomputable def carnotEff (r : Reservoirs) : ℝ := 1 - r.Tc / r.Th

/-- Heat ratio `Q_c / Q_h` of a cycle.

循环的热量比 `Q_c / Q_h`。 -/
noncomputable def heatRatio {r : Reservoirs} (e : Engine r) : ℝ := e.Qc / e.Qh

/-- The Clausius combination `Q_h / T_h - Q_c / T_c` of the card.

理论卡中的 Clausius 组合 `Q_h / T_h - Q_c / T_c`。 -/
noncomputable def clausius {r : Reservoirs} (e : Engine r) : ℝ := e.Qh / r.Th - e.Qc / r.Tc

/-- Entropy production of the cycle, `σ = Q_c / T_c - Q_h / T_h`.  This is the
entropy change of the two reservoirs over one cycle (`-Q_h/T_h` for the hot one
and `+Q_c/T_c` for the cold one); the working substance contributes nothing
because the process is cyclic.

循环的熵产生 `σ = Q_c / T_c - Q_h / T_h`。这是一个循环中两个热源的熵变之和
（高温热源 `-Q_h/T_h`，低温热源 `+Q_c/T_c`）；工质经历循环，贡献为零。 -/
noncomputable def entropyProduction {r : Reservoirs} (e : Engine r) : ℝ := e.Qc / r.Tc - e.Qh / r.Th

/-- Second law (entropy form): the entropy production of the cycle is
nonnegative, `0 ≤ σ`.

第二定律（熵形式）：循环的熵产生非负，即 `0 ≤ σ`。 -/
def Admissible {r : Reservoirs} (e : Engine r) : Prop := 0 ≤ entropyProduction e

/-- A reversible cycle: the entropy production vanishes, `σ = 0`.

可逆循环：熵产生为零，即 `σ = 0`。 -/
def Reversible {r : Reservoirs} (e : Engine r) : Prop := entropyProduction e = 0

/-- An irreversible cycle: the entropy production is strictly positive,
`0 < σ`.

不可逆循环：熵产生严格为正，即 `0 < σ`。 -/
def Irreversible {r : Reservoirs} (e : Engine r) : Prop := 0 < entropyProduction e

/-- Kelvin–Planck setting: the cycle exchanges heat only with the hot
reservoir, i.e. `Q_c = 0`.

Kelvin–Planck 情形：循环只与高温热源交换热量，即 `Q_c = 0`。 -/
def IsSingleReservoir {r : Reservoirs} (e : Engine r) : Prop := e.Qc = 0

/-! ### Unfolding lemmas for the predicates

The card's assumptions are *not* hidden inside opaque structures: these
`Iff.rfl` lemmas expose each predicate as the corresponding inequality. -/

theorem admissible_iff {r : Reservoirs} (e : Engine r) :
    Admissible e ↔ 0 ≤ entropyProduction e := Iff.rfl

theorem reversible_iff {r : Reservoirs} (e : Engine r) :
    Reversible e ↔ entropyProduction e = 0 := Iff.rfl

theorem irreversible_iff {r : Reservoirs} (e : Engine r) :
    Irreversible e ↔ 0 < entropyProduction e := Iff.rfl

theorem isSingleReservoir_iff {r : Reservoirs} (e : Engine r) :
    IsSingleReservoir e ↔ e.Qc = 0 := Iff.rfl

/-! ### Algebraic operations on cycles -/

/-- Time reversal of a cycle: heat exchanges and work all change sign.
Temperatures are unchanged, so the reversed cycle still lives over the same two
reservoirs.

循环的时间反演：两次热交换与功全部变号。温度不变，故反演后的循环仍在同样的两个
热源之间。 -/
def reverse {r : Reservoirs} (e : Engine r) : Engine r where
  Qh := -e.Qh
  Qc := -e.Qc
  W := -e.W
  energy_balance := by
    rw [e.energy_balance]
    ring

/-- Superposition of two cycles over the same reservoirs: the heat exchanges
and the work add.  The first law is preserved, so the superposition is again a
cycle of the same model class.

同一热源上两个循环的叠加：热交换与功相加。第一定律保持，故叠加仍是同一模型类中的
循环。 -/
def composite {r : Reservoirs} (e₁ e₂ : Engine r) : Engine r where
  Qh := e₁.Qh + e₂.Qh
  Qc := e₁.Qc + e₂.Qc
  W := e₁.W + e₂.W
  energy_balance := by
    rw [e₁.energy_balance, e₂.energy_balance]
    ring

/-- Scaling of a cycle by a real factor, e.g. running `n` identical cycles.
Heat exchanges and work scale linearly.

按实数因子缩放一个循环（例如连续运行 `n` 个相同循环）：热交换与功线性缩放。 -/
def scale {r : Reservoirs} (a : ℝ) (e : Engine r) : Engine r where
  Qh := a * e.Qh
  Qc := a * e.Qc
  W := a * e.W
  energy_balance := by
    rw [e.energy_balance]
    ring

/-- The reversible Carnot reference device over `r` with hot-side heat `a`: it
takes `a` from the hot reservoir, rejects `a · T_c / T_h` to the cold one and
delivers `a · (1 - T_c / T_h)`.  Its entropy production is zero, and its
efficiency is exactly `η_C`.

`r` 上取高温侧热量 `a` 的可逆 Carnot 参考器件：从高温热源吸收 `a`，向低温热源放出
`a · T_c / T_h`，输出 `a · (1 - T_c / T_h)`。其熵产生为零，效率恰为 `η_C`。 -/
noncomputable def carnotReference {r : Reservoirs} (a : ℝ) : Engine r where
  Qh := a
  Qc := a * r.Tc / r.Th
  W := a - a * r.Tc / r.Th
  energy_balance := by ring

/-- Couple a cycle `e` to the *reversed* Carnot reference device, scaled so that
the composite rejects exactly `e.Qc` to the cold reservoir through the reference
device.  The composite then exchanges no heat with the cold reservoir at all.

把循环 `e` 与反向运行的 Carnot 参考器件耦合，并选取参考器件的规模使其恰好把
`e.Qc` 的热量送回低温热源。于是复合循环完全不与低温热源交换热量。 -/
noncomputable def absorbingComposite {r : Reservoirs} (e : Engine r) : Engine r :=
  composite e (reverse (carnotReference (e.Qc * r.Th / r.Tc)))

/-- A cycle is operationally reversible when both it and its time reversal are
permitted by the second law.

当循环及其时间反演都被第二定律允许时，称该循环在操作意义上可逆。 -/
def OperationallyReversible {r : Reservoirs} (e : Engine r) : Prop :=
  Admissible e ∧ Admissible (reverse e)

/-! ### Projection lemmas for the operations

These are definitional, and they are what the algebraic proofs rewrite with. -/

@[simp] theorem reverse_Qh {r : Reservoirs} (e : Engine r) : (reverse e).Qh = -e.Qh := rfl
@[simp] theorem reverse_Qc {r : Reservoirs} (e : Engine r) : (reverse e).Qc = -e.Qc := rfl
@[simp] theorem reverse_W {r : Reservoirs} (e : Engine r) : (reverse e).W = -e.W := rfl

@[simp] theorem composite_Qh {r : Reservoirs} (e₁ e₂ : Engine r) :
    (composite e₁ e₂).Qh = e₁.Qh + e₂.Qh := rfl
@[simp] theorem composite_Qc {r : Reservoirs} (e₁ e₂ : Engine r) :
    (composite e₁ e₂).Qc = e₁.Qc + e₂.Qc := rfl
@[simp] theorem composite_W {r : Reservoirs} (e₁ e₂ : Engine r) :
    (composite e₁ e₂).W = e₁.W + e₂.W := rfl

@[simp] theorem scale_Qh {r : Reservoirs} (a : ℝ) (e : Engine r) :
    (scale a e).Qh = a * e.Qh := rfl
@[simp] theorem scale_Qc {r : Reservoirs} (a : ℝ) (e : Engine r) :
    (scale a e).Qc = a * e.Qc := rfl
@[simp] theorem scale_W {r : Reservoirs} (a : ℝ) (e : Engine r) :
    (scale a e).W = a * e.W := rfl

@[simp] theorem carnotReference_Qh {r : Reservoirs} (a : ℝ) :
    (carnotReference (r := r) a).Qh = a := rfl
@[simp] theorem carnotReference_Qc {r : Reservoirs} (a : ℝ) :
    (carnotReference (r := r) a).Qc = a * r.Tc / r.Th := rfl
@[simp] theorem carnotReference_W {r : Reservoirs} (a : ℝ) :
    (carnotReference (r := r) a).W = a - a * r.Tc / r.Th := rfl

/-! ### Units and reference-state conventions -/

/-- Symbol, unit and reference-state convention of the two reservoir
temperatures.

两个热源温度所使用的符号、单位与参考态约定。 -/
def carnotTemperatureConvention : QuantityConvention where
  symbol := "T_h, T_c"
  unit := "K (absolute thermodynamic temperature)"
  reference := "two reservoirs held at fixed absolute temperatures, T_h > T_c > 0"

/-- Symbol, unit and reference-state convention of the per-cycle energy
bookkeeping: `η`, `η_C` and `Q_c / Q_h` are dimensionless, all heats and the
work are energies per cycle.

每循环能量记账的符号、单位与参考态约定：`η`、`η_C` 与 `Q_c / Q_h` 无量纲；所有热量
与功均为每循环的能量。 -/
def carnotEnergyConvention : QuantityConvention where
  symbol := "Q_h, Q_c, W, η, η_C"
  unit := "J per cycle for Q_h, Q_c, W; dimensionless for η, η_C"
  reference := "one complete cycle of a cyclic engine exchanging heat only with the two reservoirs"

end Carnot
