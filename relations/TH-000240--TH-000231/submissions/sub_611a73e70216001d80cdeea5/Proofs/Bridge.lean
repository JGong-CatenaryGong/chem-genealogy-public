import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 桥引理 / Bridge lemmas

【中文】本模块证明关系桥需要的初等实分析事实：归一化产额的正性、小于 1、严格单调性；
把左端选择定则转成亮通道速率律；以及构造出的校准测量模型满足桥 BR1。

[English] This module proves the elementary real-analysis facts needed by the relation bridge:
positivity, being below 1, and strict monotonicity of the normalized yield; conversion of the left
selection rule into the bright-channel rate law; and satisfaction of bridge BR1 by the constructed
calibrated measurement model.
-/

noncomputable section

namespace ChemRelation

/-- 归一化产额在正速率与正标尺下严格为正。 -/
lemma normalizedYield_pos {rate c : ℝ} (hrate : 0 < rate) (hc : 0 < c) :
    0 < normalizedYield rate c := by
  unfold normalizedYield
  exact div_pos hrate (by linarith)

/-- 归一化产额在正标尺下严格小于 1。 -/
lemma normalizedYield_lt_one {rate c : ℝ} (hrate : 0 < rate) (hc : 0 < c) :
    normalizedYield rate c < 1 := by
  unfold normalizedYield
  rw [div_lt_one (by linarith : (0 : ℝ) < rate + c)]
  linarith

/-- 归一化产额关于速率严格递增。 -/
lemma normalizedYield_strictMono {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    normalizedYield a c < normalizedYield b c := by
  have hb : 0 < b := lt_trans ha hab
  have hdena : 0 < a + c := by linarith
  have hdenb : 0 < b + c := by linarith
  unfold normalizedYield
  rw [div_lt_div_iff₀ hdena hdenb]
  nlinarith

/-- 左端平行偶极选择定则的速率形式：亮通道速率等于单体速率的两倍。 -/
theorem parallel_bright_rate_law (kappa : ℝ) (mu : FRENKEL2.Dipole) :
    BrightRateLaw kappa mu (FRENKEL2.muPlus mu mu) :=
  (FRENKEL2.parallel_radiative_rates kappa mu).1

/-- 左端反平行偶极选择定则的速率形式：亮通道（`-` 态）速率等于单体速率的两倍。 -/
theorem antiparallel_bright_rate_law (kappa : ℝ) (mu : FRENKEL2.Dipole) :
    BrightRateLaw kappa mu (FRENKEL2.muMinus mu (-mu)) :=
  (FRENKEL2.antiparallel_radiative_rates kappa mu).2

/-- 由左端数据与桥 BR1 构造的校准测量模型。 -/
def brightModel (kappa : ℝ) (mu bright : FRENKEL2.Dipole) (c : ℝ)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu) (hc : 0 < c)
    (hBright : BrightRateLaw kappa mu bright) : AIEOBS.MeasurementModel :=
  normalizedModel (FRENKEL2.monomerRate kappa mu)
    (FRENKEL2.radiativeRate kappa bright) c 1
    (mul_pos hkappa hmu)
    (by
      have hm : 0 < FRENKEL2.monomerRate kappa mu := mul_pos hkappa hmu
      rw [hBright]
      exact mul_pos (by norm_num) hm)
    hc (by norm_num)

/-- 构造出的测量模型满足桥 BR1（产额归一化与状态角色对齐）。 -/
theorem brightModel_yield_alignment (kappa : ℝ) (mu bright : FRENKEL2.Dipole) (c : ℝ)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu) (hc : 0 < c)
    (hBright : BrightRateLaw kappa mu bright) :
    YieldAlignment kappa mu bright c
      (brightModel kappa mu bright c hkappa hmu hc hBright) := by
  refine ⟨hc, ?_, ?_⟩ <;> rfl

/-- 构造出的测量模型满足校正条件：`g_ref B_ref = 1 = g_agg B_agg`。 -/
theorem brightModel_calibrated (kappa : ℝ) (mu bright : FRENKEL2.Dipole) (c : ℝ)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu) (hc : 0 < c)
    (hBright : BrightRateLaw kappa mu bright) :
    AIEOBS.Calibrated (brightModel kappa mu bright c hkappa hmu hc hBright) := by
  unfold AIEOBS.Calibrated AIEOBS.gain brightModel normalizedModel
  simp

end ChemRelation
