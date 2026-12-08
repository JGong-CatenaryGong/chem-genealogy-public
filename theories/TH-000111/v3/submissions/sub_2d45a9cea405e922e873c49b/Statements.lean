/-
  TH-000111 — Carnot Theorem and Reversible Efficiency
  Statements module.

  This module states the card's conclusions in the card's own orientation.

  * `carnot_theorem` is the capstone: for a cyclic engine `e` over two fixed
    reservoirs, with `Q_h > 0` and the second law in entropy form `σ ≥ 0`, it
    simultaneously yields
    - the bound `η ≤ η_C`,
    - `η = η_C ↔ reversible`,
    - the card's equivalent Clausius form `Q_h/T_h - Q_c/T_c ≤ 0` and its
      equality case,
    - strictness for irreversible cycles,
    - `η ≤ 1` for a forward engine.
  * `carnot_theorem_kelvin_planck` derives the bound from the single-reservoir
    Kelvin–Planck statement alone.
  * `irreversibility_strictly_reduces` states the card's "irreversibility
    strictly reduces efficiency" with irreversibility spelled as the negation of
    reversibility.
  * The `Carnot.Demo` section instantiates everything on one concrete pair of
    reservoirs `T_h = 400 K`, `T_c = 300 K` with explicit heats, giving exact
    numerical efficiencies, and exhibits a hypothetical super-Carnot engine whose
    composite with the reversed reversible device is a single-reservoir cycle
    with positive work.  This provides the non-vacuity and non-triviality
    evidence.

  理论卡 TH-000111 —— Carnot 定理与可逆热机效率，陈述模块。

  本模块按理论卡自身的书写方向陈述结论。

  * `carnot_theorem` 是总定理：对两个固定热源上的循环热机 `e`，在 `Q_h > 0` 且
    第二定律以熵形式 `σ ≥ 0` 成立时，同时给出
    - 上限 `η ≤ η_C`；
    - `η = η_C ↔ 可逆`；
    - 理论卡等价的 Clausius 形式 `Q_h/T_h - Q_c/T_c ≤ 0` 及其等号情形；
    - 不可逆循环的严格不等式；
    - 正向热机的 `η ≤ 1`。
  * `carnot_theorem_kelvin_planck` 仅由单热源 Kelvin–Planck 陈述导出该上限。
  * `irreversibility_strictly_reduces` 用“可逆性的否定”表述理论卡的“不可逆性
    严格降低效率”。
  * `Carnot.Demo` 段在一对具体热源（`T_h = 400 K`、`T_c = 300 K`）上以显式热量
    实例化上述全部结论，给出精确的数值效率，并展示一个假想的超 Carnot 热机与反向
    可逆器件复合后得到输出正功的单热源循环。这提供非空性与非平凡性证据。
-/
import Proofs

set_option autoImplicit false

namespace Carnot

open ChemLean.Kernel

variable {r : Reservoirs}

/-! ## Card-level statements -/

/-- **Carnot theorem (card form).**  For a cyclic engine exchanging heat only
with the two fixed reservoirs, with `Q_h > 0` and nonnegative entropy
production: the efficiency is at most `η_C = 1 - T_c/T_h`; equality holds exactly
for reversible operation; the card's Clausius inequality `Q_h/T_h - Q_c/T_c ≤ 0`
holds and vanishes exactly for reversible operation; irreversible cycles are
strictly less efficient than `η_C`; and a forward engine has `η ≤ 1`.

**Carnot 定理（卡片形式）。** 对只与这两个固定热源交换热量、`Q_h > 0` 且熵产生非负
的循环热机：效率不超过 `η_C = 1 - T_c/T_h`；等号恰在可逆运行时成立；理论卡的
Clausius 不等式 `Q_h/T_h - Q_c/T_c ≤ 0` 成立且恰在可逆运行时取零；不可逆循环效率
严格小于 `η_C`；正向热机满足 `η ≤ 1`。 -/
theorem carnot_theorem (e : Engine r) (hAdm : Admissible e) (hQh : 0 < e.Qh) :
    eff e ≤ carnotEff r ∧
      (eff e = carnotEff r ↔ Reversible e) ∧
      clausius e ≤ 0 ∧
      (clausius e = 0 ↔ Reversible e) ∧
      (Irreversible e → eff e < carnotEff r) ∧
      (0 ≤ e.Qc → eff e ≤ 1) := by
  have hbound : eff e ≤ carnotEff r := carnot_bound e hAdm hQh
  refine ⟨hbound, carnot_equality_iff e hQh, ?_, ?_, ?_, ?_⟩
  · exact (carnot_bound_iff_clausius e hQh).mp hbound
  · exact (carnot_equality_iff_clausius e hQh).symm.trans (carnot_equality_iff e hQh)
  · intro hirr
    exact carnot_strict_of_irreversible e hQh hirr
  · intro hQc
    exact eff_le_one e hQh hQc

/-- **Carnot theorem from Kelvin–Planck.**  The single-reservoir Kelvin–Planck
statement alone already gives the bound, the Clausius form and the equality
characterization; no separate entropy-form premise is needed.

**由 Kelvin–Planck 得到的 Carnot 定理。** 仅凭单热源 Kelvin–Planck 陈述即可给出
上限、Clausius 形式与等号刻画，不需要另外的熵形式前提。 -/
theorem carnot_theorem_kelvin_planck
    (hKP : ∀ e : Engine r, IsSingleReservoir e → e.W ≤ 0) (e : Engine r) (hQh : 0 < e.Qh) :
    eff e ≤ carnotEff r ∧ clausius e ≤ 0 ∧ (eff e = carnotEff r ↔ Reversible e) := by
  have hAdm : Admissible e := clausius_inequality_of_kelvin_planck hKP e
  have hbound : eff e ≤ carnotEff r := carnot_bound e hAdm hQh
  exact ⟨hbound, (carnot_bound_iff_clausius e hQh).mp hbound, carnot_equality_iff e hQh⟩

/-- **Irreversibility strictly reduces efficiency.**  An admissible cycle that is
not reversible lies strictly below `η_C`.

**不可逆性严格降低效率。** 满足第二定律但不可逆的循环严格低于 `η_C`。 -/
theorem irreversibility_strictly_reduces (e : Engine r) (hAdm : Admissible e)
    (hQh : 0 < e.Qh) (hirr : ¬ Reversible e) : eff e < carnotEff r := by
  have h : Irreversible e := (irreversible_iff_not_reversible e hAdm).mpr hirr
  exact carnot_strict_of_irreversible e hQh h

/-- **Reversible engines have one common efficiency.**  Two reversible cycles
over the same reservoirs deliver the same efficiency, whatever else differs
between them: the efficiency is fixed by the two temperatures alone.

**可逆热机有唯一的共同效率。** 同一热源上的两个可逆循环效率相同，与两者的其他差异
无关：效率只由两个温度决定。 -/
theorem reversible_efficiency_unique (e₁ e₂ : Engine r) (h₁ : Reversible e₁)
    (h₂ : Reversible e₂) (hQ₁ : 0 < e₁.Qh) (hQ₂ : 0 < e₂.Qh) : eff e₁ = eff e₂ :=
  reversible_eff_eq e₁ e₂ h₁ h₂ hQ₁ hQ₂

/-- The efficiency of a reversible cycle is the Carnot efficiency of the
reservoirs.

可逆循环的效率就是热源的 Carnot 效率。 -/
theorem reversible_efficiency_eq_carnot (e : Engine r) (hrev : Reversible e)
    (hQh : 0 < e.Qh) : eff e = carnotEff r :=
  reversible_eff_eq_carnotEff e hrev hQh

/-! ## Concrete witnesses -/

namespace Demo

/-- The hot reservoir state, taken from the shared kernel `ThermoState`.

取自共享 kernel `ThermoState` 的高温热源状态。 -/
def hotState : ThermoState where
  T := 400
  P := 1
  V := 1
  U := 0
  H := 0
  S := 0
  G := 0
  A := 0
  T_pos := by norm_num
  P_pos := by norm_num
  V_pos := by norm_num

/-- The cold reservoir state, taken from the shared kernel `ThermoState`.

取自共享 kernel `ThermoState` 的低温热源状态。 -/
def coldState : ThermoState where
  T := 300
  P := 1
  V := 1
  U := 0
  H := 0
  S := 0
  G := 0
  A := 0
  T_pos := by norm_num
  P_pos := by norm_num
  V_pos := by norm_num

/-- The two reservoirs `T_h = 400 K`, `T_c = 300 K`, built through the kernel
`ThermoState` bridge, so `η_C = 1 - 300/400 = 1/4`.

两个热源 `T_h = 400 K`、`T_c = 300 K`，经 kernel `ThermoState` 桥接构造，故
`η_C = 1 - 300/400 = 1/4`。 -/
def reservoirs : Reservoirs :=
  Reservoirs.ofThermoStates hotState coldState (by show (300 : ℝ) < 400; norm_num)

/-- The hot reservoir temperature agrees with the kernel state.

高温热源温度与 kernel 状态一致。 -/
theorem reservoirs_Th : reservoirs.Th = 400 := rfl

/-- The cold reservoir temperature agrees with the kernel state.

低温热源温度与 kernel 状态一致。 -/
theorem reservoirs_Tc : reservoirs.Tc = 300 := rfl

/-- A reversible engine: `Q_h = 400`, `Q_c = 300`, `W = 100`; the heat ratio is
exactly `T_c/T_h = 3/4`.

一个可逆热机：`Q_h = 400`、`Q_c = 300`、`W = 100`；热量比恰为 `T_c/T_h = 3/4`。 -/
def carnotEngine : Engine reservoirs := ⟨400, 300, 100, by norm_num⟩

/-- An irreversible engine between the same reservoirs: `Q_h = 400`,
`Q_c = 320`, `W = 80`.

同一热源上的一个不可逆热机：`Q_h = 400`、`Q_c = 320`、`W = 80`。 -/
def irrevEngine : Engine reservoirs := ⟨400, 320, 80, by norm_num⟩

/-- A hypothetical super-Carnot engine: `Q_h = 400`, `Q_c = 280`, `W = 120`, so
`η = 0.3 > η_C = 0.25`.

一个假想的超 Carnot 热机：`Q_h = 400`、`Q_c = 280`、`W = 120`，故
`η = 0.3 > η_C = 0.25`。 -/
def violator : Engine reservoirs := ⟨400, 280, 120, by norm_num⟩

/-- A single-reservoir engine with positive work: `Q_c = 0`, `W = 200`.  This is
exactly the object excluded by Kelvin–Planck.

输出正功的单热源热机：`Q_c = 0`、`W = 200`。这正是 Kelvin–Planck 陈述所排除的对象。 -/
def perpetuumMobile : Engine reservoirs := ⟨200, 0, 200, by norm_num⟩

theorem carnotEngine_eff : eff carnotEngine = 1 / 4 := by
  show (100 : ℝ) / 400 = 1 / 4
  norm_num

theorem carnotEngine_carnotEff : carnotEff reservoirs = 1 / 4 := by
  show (1 : ℝ) - 300 / 400 = 1 / 4
  norm_num

theorem carnotEngine_reversible : Reversible carnotEngine := by
  rw [reversible_iff]
  show (300 : ℝ) / 300 - 400 / 400 = 0
  norm_num

theorem carnotEngine_admissible : Admissible carnotEngine := by
  rw [admissible_iff]
  show (0 : ℝ) ≤ 300 / 300 - 400 / 400
  norm_num

theorem irrevEngine_eff : eff irrevEngine = 1 / 5 := by
  show (80 : ℝ) / 400 = 1 / 5
  norm_num

theorem irrevEngine_entropyProduction : entropyProduction irrevEngine = 1 / 15 := by
  show (320 : ℝ) / 300 - 400 / 400 = 1 / 15
  norm_num

theorem irrevEngine_admissible : Admissible irrevEngine := by
  rw [admissible_iff, irrevEngine_entropyProduction]
  norm_num

theorem irrevEngine_irreversible : Irreversible irrevEngine := by
  rw [irreversible_iff, irrevEngine_entropyProduction]
  norm_num

theorem irrevEngine_clausius : clausius irrevEngine = -(1 / 15) := by
  rw [clausius_eq_neg_entropyProduction, irrevEngine_entropyProduction]

theorem violator_eff : eff violator = 3 / 10 := by
  show (120 : ℝ) / 400 = 3 / 10
  norm_num

theorem violator_entropyProduction : entropyProduction violator = -(1 / 15) := by
  show (280 : ℝ) / 300 - 400 / 400 = -(1 / 15)
  norm_num

theorem violator_not_admissible : ¬ Admissible violator := by
  rw [admissible_iff, violator_entropyProduction]
  norm_num

/-- The composite of the super-Carnot engine with the reversed reversible device
is a single-reservoir cycle whose work is `400 - 280·4/3 = 80/3 > 0`.

超 Carnot 热机与反向可逆器件的复合是一个单热源循环，其功为
`400 - 280·4/3 = 80/3 > 0`。 -/
theorem violator_composite_work : (absorbingComposite violator).W = 80 / 3 := by
  rw [absorbingComposite_W_eq]
  show (400 : ℝ) - 280 * 400 / 300 = 80 / 3
  norm_num

theorem violator_composite_positive : 0 < (absorbingComposite violator).W := by
  rw [violator_composite_work]
  norm_num

theorem violator_composite_single : IsSingleReservoir (absorbingComposite violator) :=
  absorbingComposite_singleReservoir violator

theorem perpetuumMobile_single : IsSingleReservoir perpetuumMobile :=
  rfl

theorem perpetuumMobile_work : perpetuumMobile.W = 200 := rfl

/-- Kelvin–Planck excludes the single-reservoir engine with positive work.

Kelvin–Planck 排除了输出正功的单热源热机。 -/
theorem perpetuumMobile_not_admissible : ¬ Admissible perpetuumMobile := by
  intro h
  have hW : perpetuumMobile.W ≤ 0 :=
    kelvin_planck_of_admissible perpetuumMobile h perpetuumMobile_single
  rw [perpetuumMobile_work] at hW
  norm_num at hW

/-- The reversible engine sits exactly on the Carnot bound.

可逆热机恰好落在 Carnot 上限上。 -/
theorem carnotEngine_eq_carnot : eff carnotEngine = carnotEff reservoirs := by
  rw [carnotEngine_eff, carnotEngine_carnotEff]

/-- The irreversible engine lies strictly below the Carnot bound.

不可逆热机严格低于 Carnot 上限。 -/
theorem irrevEngine_lt_carnot : eff irrevEngine < carnotEff reservoirs := by
  rw [irrevEngine_eff, carnotEngine_carnotEff]
  norm_num

/-- Non-vacuity of the primary theorem: on the concrete reservoirs the bound, the
exact numerical efficiency, the Clausius form and strictness all hold at once.

主定理的非空性：在具体热源上，上限、精确数值效率、Clausius 形式与严格不等式同时
成立。 -/
theorem nontriviality_carnot_theorem :
    eff irrevEngine ≤ carnotEff reservoirs ∧
      eff carnotEngine = carnotEff reservoirs ∧
      clausius irrevEngine ≤ 0 ∧
      eff irrevEngine < carnotEff reservoirs := by
  obtain ⟨h1, -, h3, -, -, -⟩ :=
    carnot_theorem irrevEngine irrevEngine_admissible (by show (0 : ℝ) < 400; norm_num)
  exact ⟨h1, carnotEngine_eq_carnot, h3, irrevEngine_lt_carnot⟩

/-- The bound is tight and strict where it should be: `1/4` is attained by the
reversible engine and strictly missed by the irreversible one.

上限是紧的，且该严格处严格：`1/4` 被可逆热机取到，被不可逆热机严格错过。 -/
theorem nontriviality_bound_tight :
    eff carnotEngine = carnotEff reservoirs ∧ eff irrevEngine < carnotEff reservoirs :=
  ⟨carnotEngine_eq_carnot, irrevEngine_lt_carnot⟩

/-- The Kelvin–Planck route is instantiable on the concrete reservoirs: given the
single-reservoir statement, the irreversible engine obeys the bound.

Kelvin–Planck 路线可在具体热源上实例化：给定单热源陈述，不可逆热机服从该上限。 -/
theorem nontriviality_kelvin_planck_route
    (hKP : ∀ e : Engine reservoirs, IsSingleReservoir e → e.W ≤ 0) :
    eff irrevEngine ≤ carnotEff reservoirs :=
  carnot_bound_of_kelvin_planck hKP irrevEngine (by show (0 : ℝ) < 400; norm_num)

/-- The composite-engine construction is instantiable: on the super-Carnot engine
the Kelvin–Planck conclusion fails while its hypothesis holds, which is exactly
why such an engine is inadmissible.

复合热机构造可实例化：在超 Carnot 热机上，Kelvin–Planck 的结论不成立而其前提成立，
这正是此类热机不被允许的原因。 -/
theorem nontriviality_composite_violates :
    IsSingleReservoir (absorbingComposite violator) ∧ 0 < (absorbingComposite violator).W :=
  ⟨violator_composite_single, violator_composite_positive⟩

end Demo

end Carnot
