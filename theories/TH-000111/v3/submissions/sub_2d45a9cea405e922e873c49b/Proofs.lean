/-
  TH-000111 — Carnot Theorem and Reversible Efficiency
  Proofs module.

  Mathematical content, in the order of the argument.

  1. Bookkeeping algebra.  For a cycle `e` over the reservoirs `r` the first law
     `W = Q_h - Q_c` gives `η = 1 - Q_c / Q_h`, and the entropy production
     `σ = Q_c/T_c - Q_h/T_h` controls the efficiency through the master identity
     `η_C - η = (T_c / Q_h) · σ`.
  2. The Carnot bound.  If the second law holds in the entropy form `σ ≥ 0`
     (`Admissible`), then `η ≤ η_C`; equality holds exactly for reversible
     cycles (`σ = 0`); irreversible cycles (`σ > 0`) lie strictly below `η_C`.
     The bound is also shown to be equivalent to the card's Clausius form
     `Q_h/T_h - Q_c/T_c ≤ 0`.
  3. Reversible devices.  Every reversible cycle delivers exactly `η_C`,
     independently of anything else about the cycle, and the reversible
     reference device `carnotReference` attains `η_C`.
  4. The composite-engine argument.  From a violation of the Carnot bound the
     engine is coupled to the *reversed* reversible device so that the composite
     exchanges no heat with the cold reservoir and delivers positive work.  This
     is a Kelvin–Planck violation, so the single-reservoir Kelvin–Planck
     statement alone implies the Clausius inequality for every two-reservoir
     cycle and hence the Carnot bound.
  5. Exhaustion and operational reversibility.  Under `σ ≥ 0` a cycle is either
     reversible or irreversible; a cycle is operationally reversible (it and its
     time reversal are both admissible) exactly when it is reversible.

  理论卡 TH-000111 —— Carnot 定理与可逆热机效率，证明模块。

  数学内容按论证顺序如下。

  1. 记账代数。热源 `r` 上的循环 `e` 由第一定律 `W = Q_h - Q_c` 得到
     `η = 1 - Q_c / Q_h`，而熵产生 `σ = Q_c/T_c - Q_h/T_h` 通过主恒等式
     `η_C - η = (T_c / Q_h) · σ` 控制效率。
  2. Carnot 上限。若第二定律以熵形式成立（`Admissible`，即 `σ ≥ 0`），则
     `η ≤ η_C`；等号恰在可逆循环（`σ = 0`）时成立；不可逆循环（`σ > 0`）严格
     低于 `η_C`。上限还与理论卡的 Clausius 形式
     `Q_h/T_h - Q_c/T_c ≤ 0` 等价。
  3. 可逆器件。每个可逆循环的效率恰为 `η_C`，与循环的其他细节无关；可逆参考
     器件 `carnotReference` 达到 `η_C`。
  4. 复合热机论证。若 Carnot 上限被违反，就把该热机与反向运行的可逆器件耦合，
     使复合热机完全不与低温热源交换热量并获得正的净功。这违反 Kelvin–Planck
     陈述；因此仅凭单热源的 Kelvin–Planck 陈述即可推出任意双热源循环的 Clausius
     不等式，从而推出 Carnot 上限。
  5. 穷尽性与操作可逆性。在 `σ ≥ 0` 下循环或可逆或不可逆；循环在操作意义上可逆
     （其本身与时间反演都被允许）当且仅当它可逆。
-/
import Definitions

set_option autoImplicit false

namespace Carnot

variable {r : Reservoirs}

/-! ## 1. Bookkeeping algebra -/

/-- The entropy production is the negative of the Clausius combination
`Q_h/T_h - Q_c/T_c` of the card.

熵产生是理论卡 Clausius 组合 `Q_h/T_h - Q_c/T_c` 的相反数。 -/
theorem entropyProduction_eq_neg_clausius (e : Engine r) :
    entropyProduction e = -clausius e := by
  unfold entropyProduction clausius
  ring

/-- The Clausius combination is the negative of the entropy production.

Clausius 组合是熵产生的相反数。 -/
theorem clausius_eq_neg_entropyProduction (e : Engine r) :
    clausius e = -entropyProduction e := by
  rw [entropyProduction_eq_neg_clausius]
  ring

/-- Definitional unfolding of `η_C = 1 - T_c / T_h`.

`η_C = 1 - T_c / T_h` 的定义展开。 -/
theorem carnotEff_eq (r : Reservoirs) : carnotEff r = 1 - r.Tc / r.Th := rfl

/-- Efficiency expressed through the heat ratio: `η = 1 - Q_c / Q_h`.  This uses
the first law `W = Q_h - Q_c`.

用热量比表示效率：`η = 1 - Q_c / Q_h`。这里用到第一定律 `W = Q_h - Q_c`。 -/
theorem eff_eq_one_sub_heatRatio (e : Engine r) (hQh : e.Qh ≠ 0) :
    eff e = 1 - heatRatio e := by
  unfold eff heatRatio
  rw [e.energy_balance]
  field_simp

/-- **Master identity.**  The excess of the Carnot efficiency over the actual
efficiency is the entropy production times `T_c / Q_h`:
`η_C - η = (T_c / Q_h) · σ`.

**主恒等式。** Carnot 效率超出实际效率的部分等于熵产生乘以 `T_c / Q_h`：
`η_C - η = (T_c / Q_h) · σ`。 -/
theorem carnotEff_sub_eff (e : Engine r) (hQh : e.Qh ≠ 0) :
    carnotEff r - eff e = (r.Tc / e.Qh) * entropyProduction e := by
  unfold eff carnotEff entropyProduction
  rw [e.energy_balance]
  have hTc : r.Tc ≠ 0 := r.Tc_ne_zero
  have hTh : r.Th ≠ 0 := r.Th_ne_zero
  field_simp
  ring

/-- The master identity in the orientation `η = η_C - (T_c/Q_h)·σ`.

主恒等式的另一书写方向：`η = η_C - (T_c/Q_h)·σ`。 -/
theorem eff_eq_carnotEff_sub (e : Engine r) (hQh : e.Qh ≠ 0) :
    eff e = carnotEff r - (r.Tc / e.Qh) * entropyProduction e := by
  have h := carnotEff_sub_eff e hQh
  linarith

/-- The Carnot efficiency of two reservoirs is strictly positive.

两个热源的 Carnot 效率严格为正。 -/
theorem carnotEff_pos (r : Reservoirs) : 0 < carnotEff r := by
  have h : r.Tc / r.Th < 1 := r.Tc_div_Th_lt_one
  unfold carnotEff
  linarith

/-- The Carnot efficiency of two reservoirs is strictly below one.

两个热源的 Carnot 效率严格小于一。 -/
theorem carnotEff_lt_one (r : Reservoirs) : carnotEff r < 1 := by
  have h : 0 < r.Tc / r.Th := r.Tc_div_Th_pos
  unfold carnotEff
  linarith

/-! ## 2. The Carnot bound and its refinements -/

/-- **Carnot bound.**  A cycle over the two reservoirs whose entropy production
is nonnegative (second law, entropy form) has efficiency at most `η_C`.

**Carnot 上限。** 若两个热源上的循环满足熵产生非负（第二定律的熵形式），则其效率
不超过 `η_C`。 -/
theorem carnot_bound (e : Engine r) (hAdm : Admissible e) (hQh : 0 < e.Qh) :
    eff e ≤ carnotEff r := by
  have hsub := carnotEff_sub_eff e (ne_of_gt hQh)
  have hcoef : 0 < r.Tc / e.Qh := div_pos r.Tc_pos hQh
  have hσ : 0 ≤ entropyProduction e := hAdm
  have hnn : 0 ≤ (r.Tc / e.Qh) * entropyProduction e := mul_nonneg (le_of_lt hcoef) hσ
  linarith

/-- The order relation between `η` and `η_C` is *equivalent* to the sign of the
entropy production.  This is the master identity plus positivity of `T_c/Q_h`.

`η` 与 `η_C` 的序关系与熵产生的符号**等价**。这是主恒等式加上 `T_c/Q_h` 的正性。 -/
theorem eff_le_carnotEff_iff (e : Engine r) (hQh : 0 < e.Qh) :
    eff e ≤ carnotEff r ↔ Admissible e := by
  have hsub := carnotEff_sub_eff e (ne_of_gt hQh)
  have hcoef : 0 < r.Tc / e.Qh := div_pos r.Tc_pos hQh
  rw [← sub_nonneg, hsub, mul_nonneg_iff_of_pos_left hcoef]
  exact (admissible_iff e).symm

/-- Equality `η = η_C` holds exactly for reversible cycles.

等号 `η = η_C` 恰在可逆循环时成立。 -/
theorem carnot_equality_iff (e : Engine r) (hQh : 0 < e.Qh) :
    eff e = carnotEff r ↔ Reversible e := by
  have hsub := carnotEff_sub_eff e (ne_of_gt hQh)
  have hcoef : 0 < r.Tc / e.Qh := div_pos r.Tc_pos hQh
  constructor
  · intro h
    have hz : (r.Tc / e.Qh) * entropyProduction e = 0 := by
      rw [← hsub, sub_eq_zero]
      exact h.symm
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hcoef)
  · intro h
    have hz : entropyProduction e = 0 := h
    have hzero : (r.Tc / e.Qh) * entropyProduction e = 0 := by rw [hz, mul_zero]
    have : carnotEff r - eff e = 0 := by rw [hsub, hzero]
    linarith

/-- Strict inequality `η < η_C` for irreversible cycles.

不可逆循环严格不等式 `η < η_C`。 -/
theorem carnot_strict_of_irreversible (e : Engine r) (hQh : 0 < e.Qh)
    (hirr : Irreversible e) : eff e < carnotEff r := by
  have hsub := carnotEff_sub_eff e (ne_of_gt hQh)
  have hcoef : 0 < r.Tc / e.Qh := div_pos r.Tc_pos hQh
  have hσ : 0 < entropyProduction e := hirr
  have hpos : 0 < (r.Tc / e.Qh) * entropyProduction e := mul_pos hcoef hσ
  linarith

/-- The order relation between `η` and `η_C` is equivalent to the card's
Clausius inequality `Q_h/T_h - Q_c/T_c ≤ 0`.

`η` 与 `η_C` 的序关系等价于理论卡的 Clausius 不等式
`Q_h/T_h - Q_c/T_c ≤ 0`。 -/
theorem carnot_bound_iff_clausius (e : Engine r) (hQh : 0 < e.Qh) :
    eff e ≤ carnotEff r ↔ clausius e ≤ 0 := by
  have hsub := carnotEff_sub_eff e (ne_of_gt hQh)
  have hcoef : 0 < r.Tc / e.Qh := div_pos r.Tc_pos hQh
  rw [← sub_nonneg, hsub, clausius_eq_neg_entropyProduction,
    mul_nonneg_iff_of_pos_left hcoef]
  constructor <;> intro h <;> linarith

/-- Equality in the card's Clausius form holds exactly for reversible cycles.

理论卡 Clausius 形式的等号恰在可逆循环时成立。 -/
theorem carnot_equality_iff_clausius (e : Engine r) (hQh : 0 < e.Qh) :
    eff e = carnotEff r ↔ clausius e = 0 := by
  rw [carnot_equality_iff e hQh, reversible_iff, clausius_eq_neg_entropyProduction,
    neg_eq_zero]

/-- For a forward engine (`Q_c ≥ 0`) the efficiency is at most one.

对正向运行的热机（`Q_c ≥ 0`），效率不超过一。 -/
theorem eff_le_one (e : Engine r) (hQh : 0 < e.Qh) (hQc : 0 ≤ e.Qc) :
    eff e ≤ 1 := by
  rw [eff_eq_one_sub_heatRatio e (ne_of_gt hQh)]
  have hr : 0 ≤ heatRatio e := div_nonneg hQc (le_of_lt hQh)
  linarith

/-! ## 3. Reversible devices -/

/-- The reversible reference device has zero entropy production.

可逆参考器件的熵产生为零。 -/
theorem carnotReference_entropyProduction (a : ℝ) :
    entropyProduction (carnotReference (r := r) a) = 0 := by
  unfold entropyProduction
  rw [carnotReference_Qc, carnotReference_Qh]
  have hTc : r.Tc ≠ 0 := r.Tc_ne_zero
  have hTh : r.Th ≠ 0 := r.Th_ne_zero
  field_simp
  ring

/-- The reversible reference device is reversible.

可逆参考器件是可逆的。 -/
theorem carnotReference_reversible (a : ℝ) : Reversible (carnotReference (r := r) a) :=
  carnotReference_entropyProduction a

/-- The reversible reference device is admissible.

可逆参考器件满足第二定律。 -/
theorem carnotReference_admissible (a : ℝ) : Admissible (carnotReference (r := r) a) := by
  rw [admissible_iff, carnotReference_entropyProduction]

/-- The reversible reference device attains exactly `η_C`.

可逆参考器件的效率恰为 `η_C`。 -/
theorem carnotReference_eff (a : ℝ) (ha : a ≠ 0) :
    eff (carnotReference (r := r) a) = carnotEff r := by
  unfold eff carnotEff
  rw [carnotReference_W, carnotReference_Qh]
  field_simp

/-- Every reversible cycle delivers exactly `η_C`.

每个可逆循环的效率恰为 `η_C`。 -/
theorem reversible_eff_eq_carnotEff (e : Engine r) (hrev : Reversible e) (hQh : 0 < e.Qh) :
    eff e = carnotEff r :=
  (carnot_equality_iff e hQh).mpr hrev

/-- **All reversible engines between the same reservoirs have the same
efficiency.**  Two reversible cycles over the same reservoirs deliver the same
efficiency `η_C`, whatever else distinguishes them.

**相同热源间的一切可逆热机效率相同。** 同一热源上的两个可逆循环效率相同，都等于
`η_C`，与两者的其他细节无关。 -/
theorem reversible_eff_eq (e₁ e₂ : Engine r) (h₁ : Reversible e₁) (h₂ : Reversible e₂)
    (hQ₁ : 0 < e₁.Qh) (hQ₂ : 0 < e₂.Qh) : eff e₁ = eff e₂ := by
  rw [reversible_eff_eq_carnotEff e₁ h₁ hQ₁, reversible_eff_eq_carnotEff e₂ h₂ hQ₂]

/-- The reference device and any reversible cycle agree in efficiency.

参考器件与任意可逆循环的效率一致。 -/
theorem carnotReference_eff_eq_reversible (a : ℝ) (ha : a ≠ 0) (e : Engine r)
    (hrev : Reversible e) (hQh : 0 < e.Qh) :
    eff (carnotReference (r := r) a) = eff e := by
  rw [carnotReference_eff a ha, reversible_eff_eq_carnotEff e hrev hQh]

/-! ## 4. Operations on cycles -/

/-- Time reversal negates the entropy production.

时间反演使熵产生变号。 -/
theorem entropyProduction_reverse (e : Engine r) :
    entropyProduction (reverse e) = -entropyProduction e := by
  unfold entropyProduction
  rw [reverse_Qc, reverse_Qh]
  ring

/-- Superposition adds entropy productions.

叠加使熵产生相加。 -/
theorem entropyProduction_composite (e₁ e₂ : Engine r) :
    entropyProduction (composite e₁ e₂) =
      entropyProduction e₁ + entropyProduction e₂ := by
  unfold entropyProduction
  rw [composite_Qc, composite_Qh]
  have hTc : r.Tc ≠ 0 := r.Tc_ne_zero
  have hTh : r.Th ≠ 0 := r.Th_ne_zero
  field_simp
  ring

/-- Scaling scales the entropy production.

缩放按同一因子缩放熵产生。 -/
theorem entropyProduction_scale (a : ℝ) (e : Engine r) :
    entropyProduction (scale a e) = a * entropyProduction e := by
  unfold entropyProduction
  rw [scale_Qc, scale_Qh]
  have hTc : r.Tc ≠ 0 := r.Tc_ne_zero
  have hTh : r.Th ≠ 0 := r.Th_ne_zero
  field_simp

/-! ## 5. Kelvin–Planck, the composite engine, and the Carnot bound -/

/-- **Kelvin–Planck consequence of the second law.**  A cycle that exchanges
heat only with the hot reservoir can only deliver nonpositive work.

**第二定律的 Kelvin–Planck 推论。** 只与高温热源交换热量的循环，净输出功不可能
为正。 -/
theorem kelvin_planck_of_admissible (e : Engine r) (hAdm : Admissible e)
    (hsingle : IsSingleReservoir e) : e.W ≤ 0 := by
  have hQc : e.Qc = 0 := hsingle
  have hσ : entropyProduction e = -(e.Qh / r.Th) := by
    unfold entropyProduction
    rw [hQc]
    ring
  have hnn : 0 ≤ -(e.Qh / r.Th) := by
    rw [← hσ]
    exact hAdm
  have hQh : e.Qh ≤ 0 := by
    have h2 : e.Qh / r.Th ≤ 0 := by linarith
    have h3 : (e.Qh / r.Th) * r.Th ≤ 0 := by
      calc (e.Qh / r.Th) * r.Th ≤ 0 * r.Th :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt r.Th_pos)
        _ = 0 := zero_mul r.Th
    rwa [div_mul_cancel₀ e.Qh r.Th_ne_zero] at h3
  have hW : e.W = e.Qh := by
    rw [e.energy_balance, hQc]
    ring
  linarith

/-- The composite engine built from `e` and the reversed reference device
exchanges no heat with the cold reservoir.

由 `e` 与反向参考器件构成的复合热机不与低温热源交换热量。 -/
theorem absorbingComposite_Qc_zero (e : Engine r) : (absorbingComposite e).Qc = 0 := by
  unfold absorbingComposite
  rw [composite_Qc, reverse_Qc, carnotReference_Qc]
  have hTc : r.Tc ≠ 0 := r.Tc_ne_zero
  have hTh : r.Th ≠ 0 := r.Th_ne_zero
  field_simp
  ring

/-- The composite engine is a single-reservoir cycle.

复合热机是单热源循环。 -/
theorem absorbingComposite_singleReservoir (e : Engine r) :
    IsSingleReservoir (absorbingComposite e) :=
  absorbingComposite_Qc_zero e

/-- The net work of the composite engine, in closed form:
`W = Q_h - Q_c·T_h/T_c`.

复合热机净功的闭式表达：`W = Q_h - Q_c·T_h/T_c`。 -/
theorem absorbingComposite_W_eq (e : Engine r) :
    (absorbingComposite e).W = e.Qh - e.Qc * r.Th / r.Tc := by
  unfold absorbingComposite
  rw [composite_W, reverse_W, carnotReference_W]
  rw [e.energy_balance]
  have hTc : r.Tc ≠ 0 := r.Tc_ne_zero
  have hTh : r.Th ≠ 0 := r.Th_ne_zero
  field_simp
  ring

/-- If the entropy production is negative, the composite engine delivers
strictly positive work while exchanging heat only with the hot reservoir: a
Kelvin–Planck violation.

若熵产生为负，则复合热机在只与高温热源交换热量的同时输出严格正的净功，这违反
Kelvin–Planck 陈述。 -/
theorem absorbingComposite_work_pos_of_sigma_neg (e : Engine r)
    (hσ : entropyProduction e < 0) : 0 < (absorbingComposite e).W := by
  rw [absorbingComposite_W_eq]
  have hlt : e.Qc / r.Tc < e.Qh / r.Th := by
    unfold entropyProduction at hσ
    linarith
  have hmul : (e.Qc / r.Tc) * r.Th < (e.Qh / r.Th) * r.Th :=
    mul_lt_mul_of_pos_right hlt r.Th_pos
  rw [div_mul_cancel₀ e.Qh r.Th_ne_zero] at hmul
  have heq : (e.Qc / r.Tc) * r.Th = e.Qc * r.Th / r.Tc := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [heq] at hmul
  linarith

/-- **Composite-engine theorem.**  An engine whose efficiency exceeds `η_C`
would, when coupled to the reversed reversible device, yield a single-reservoir
cycle with positive work.

**复合热机定理。** 效率超过 `η_C` 的热机一旦与反向可逆器件耦合，就会给出一个输出
正功的单热源循环。 -/
theorem absorbingComposite_work_pos_of_efficiency_exceeds (e : Engine r)
    (hQh : 0 < e.Qh) (hviol : carnotEff r < eff e) : 0 < (absorbingComposite e).W := by
  have hsub := carnotEff_sub_eff e (ne_of_gt hQh)
  have hcoef : 0 < r.Tc / e.Qh := div_pos r.Tc_pos hQh
  have hneg : (r.Tc / e.Qh) * entropyProduction e < 0 := by linarith
  have hσ : entropyProduction e < 0 := by
    by_contra h
    have hnn : 0 ≤ entropyProduction e := not_lt.mp h
    have : 0 ≤ (r.Tc / e.Qh) * entropyProduction e :=
      mul_nonneg (le_of_lt hcoef) hnn
    linarith
  exact absorbingComposite_work_pos_of_sigma_neg e hσ

/-- **Kelvin–Planck implies the Clausius inequality.**  If every cycle that
exchanges heat only with a single reservoir has nonpositive work, then every
two-reservoir cycle has nonnegative entropy production.

**Kelvin–Planck 推出 Clausius 不等式。** 若每个只与单个热源交换热量的循环都有
非正功，则每个双热源循环的熵产生非负。 -/
theorem clausius_inequality_of_kelvin_planck
    (hKP : ∀ e : Engine r, IsSingleReservoir e → e.W ≤ 0) (e : Engine r) :
    Admissible e := by
  by_contra hneg
  have hσ : entropyProduction e < 0 := lt_of_not_ge hneg
  have hsingle : IsSingleReservoir (absorbingComposite e) :=
    absorbingComposite_singleReservoir e
  have hWpos : 0 < (absorbingComposite e).W :=
    absorbingComposite_work_pos_of_sigma_neg e hσ
  have hWnonpos : (absorbingComposite e).W ≤ 0 := hKP _ hsingle
  linarith

/-- **Kelvin–Planck alone gives the Carnot bound.**  No entropy-form premise is
needed: the single-reservoir statement suffices.

**仅凭 Kelvin–Planck 即可得到 Carnot 上限。** 不需要熵形式的前提：单热源陈述已经
足够。 -/
theorem carnot_bound_of_kelvin_planck
    (hKP : ∀ e : Engine r, IsSingleReservoir e → e.W ≤ 0) (e : Engine r)
    (hQh : 0 < e.Qh) : eff e ≤ carnotEff r :=
  carnot_bound e (clausius_inequality_of_kelvin_planck hKP e) hQh

/-- The single-reservoir Kelvin–Planck statement and the entropy form of the
second law are equivalent on the two-reservoir model class.

在双热源模型类上，单热源 Kelvin–Planck 陈述与第二定律的熵形式等价。 -/
theorem kelvin_planck_iff_admissible (r : Reservoirs) :
    (∀ e : Engine r, IsSingleReservoir e → e.W ≤ 0) ↔
      (∀ e : Engine r, Admissible e) :=
  ⟨fun hKP e => clausius_inequality_of_kelvin_planck hKP e,
   fun h e hsingle => kelvin_planck_of_admissible e (h e) hsingle⟩

/-- No engine exceeds the Carnot efficiency, as a negative statement.

不存在效率超过 Carnot 效率的热机（否定形式）。 -/
theorem not_efficiency_above_carnot_of_kelvin_planck
    (hKP : ∀ e : Engine r, IsSingleReservoir e → e.W ≤ 0) (e : Engine r)
    (hQh : 0 < e.Qh) : ¬ carnotEff r < eff e := by
  intro hviol
  have h := carnot_bound_of_kelvin_planck hKP e hQh
  linarith

/-! ## 6. Exhaustion and operational reversibility -/

/-- An admissible cycle is either reversible or irreversible.

满足第二定律的循环或可逆或不可逆。 -/
theorem reversible_or_irreversible (e : Engine r) (hAdm : Admissible e) :
    Reversible e ∨ Irreversible e := by
  have hσ : 0 ≤ entropyProduction e := hAdm
  rcases lt_or_eq_of_le hσ with h | h
  · exact Or.inr h
  · exact Or.inl h.symm

/-- Under the second law, irreversibility is the negation of reversibility.

在第二定律下，不可逆即可逆的否定。 -/
theorem irreversible_iff_not_reversible (e : Engine r) (hAdm : Admissible e) :
    Irreversible e ↔ ¬ Reversible e := by
  constructor
  · intro hirr hrev
    have hσ : 0 < entropyProduction e := hirr
    have h0 : entropyProduction e = 0 := hrev
    linarith
  · intro h
    have hσ : 0 ≤ entropyProduction e := hAdm
    rcases lt_or_eq_of_le hσ with hlt | heq
    · exact hlt
    · exact absurd heq.symm h

/-- The time reversal is admissible exactly when the entropy production is
nonpositive.

时间反演满足第二定律当且仅当熵产生非正。 -/
theorem admissible_reverse_iff (e : Engine r) :
    Admissible (reverse e) ↔ entropyProduction e ≤ 0 := by
  rw [admissible_iff, entropyProduction_reverse]
  constructor <;> intro h <;> linarith

/-- A cycle is operationally reversible (it and its time reversal are both
admissible) exactly when it is reversible.

循环在操作意义上可逆（其本身与时间反演都被允许）当且仅当它可逆。 -/
theorem reversible_iff_operationallyReversible (e : Engine r) :
    Reversible e ↔ OperationallyReversible e := by
  constructor
  · intro hrev
    have hσ : entropyProduction e = 0 := hrev
    refine ⟨?_, ?_⟩
    · rw [admissible_iff]
      linarith
    · rw [admissible_reverse_iff]
      linarith
  · intro hrev
    have h1 : 0 ≤ entropyProduction e := hrev.1
    have h2 : entropyProduction e ≤ 0 := (admissible_reverse_iff e).mp hrev.2
    exact le_antisymm h2 h1

end Carnot
