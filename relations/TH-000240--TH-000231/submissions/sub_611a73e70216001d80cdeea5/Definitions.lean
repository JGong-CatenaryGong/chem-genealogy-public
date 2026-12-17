import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.Order.Field.Basic

/-!
# 关系定义：桥谓词与符号映射 / Relation definitions: bridge predicates and symbol mapping

【中文】本模块只定义关系分析使用的桥谓词与构造，不重新定义任一端理论的对象。
* `ChemRelation.normalizedYield` 把左端的辐射/单体速率归一化为右端要求的 $(0,1)$ 区间内的
  无量纲量子产额候选 $r/(r+c)$；其中 $c>0$ 是显式的归一化/非辐射衰变标尺。
* `ChemRelation.BrightRateLaw` 是左端亮通道速率律（亮通道速率等于单体速率的两倍）的谓词形式。
* `ChemRelation.YieldAlignment` 是桥前提 BR1：左端单体参考态对应右端 `ref`、左端亮本征态对应
  右端 `agg`，且右端 `MeasurementModel.Phi` 按上述归一化与左端速率对齐。
* `ChemRelation.normalizedModel` 由给定正辐射速率对与正标尺 $c$ 构造一个右端 `MeasurementModel`，
  用于非空见证与边界见证。

[English] This module only defines the bridge predicates and constructions used by the relation
analysis; it does not redefine any object of either endpoint theory.
* `ChemRelation.normalizedYield` normalizes a left radiative/monomer rate into the dimensionless
  quantum-yield candidate $r/(r+c)$ in $(0,1)$ required by the right theory, where $c>0$ is an
  explicit normalization/nonradiative decay scale.
* `ChemRelation.BrightRateLaw` is the predicate form of the left bright-channel rate law (bright
  channel rate equals twice the monomer rate).
* `ChemRelation.YieldAlignment` is bridge premise BR1: the left monomer reference state corresponds
  to right `ref`, the left bright eigenstate corresponds to right `agg`, and the right
  `MeasurementModel.Phi` aligns with the left rates through the normalization above.
* `ChemRelation.normalizedModel` builds a right `MeasurementModel` from a given pair of positive
  radiative rates and a positive scale $c$; it is used for non-vacuity and boundary witnesses.
-/

noncomputable section

namespace ChemRelation

/-- 归一化产额候选：$r/(r+c)$。左端速率 $r$ 无上界，右端要求 $0<\Phi<1$，因此用正标尺 $c$
    把左端速率嵌入右端产额区间。
    
    Normalized yield candidate: $r/(r+c)$. Left rates are unbounded while the right theory requires
    $0<\Phi<1$, so the positive scale $c$ embeds left rates into the right yield interval. -/
def normalizedYield (rate c : ℝ) : ℝ :=
  rate / (rate + c)

/-- 左端亮通道速率律：亮本征态的辐射速率等于单体速率的两倍。
    
    Left bright-channel rate law: the radiative rate of the bright eigenstate equals twice the
    monomer rate. -/
def BrightRateLaw (kappa : ℝ) (mu bright : FRENKEL2.Dipole) : Prop :=
  FRENKEL2.radiativeRate kappa bright = 2 * FRENKEL2.monomerRate kappa mu

/-- 桥前提 BR1（产额归一化与状态角色对齐）：存在正标尺 $c$，右端 `ref` 的校正产额等于
    左端单体速率的归一化值 $r_{\mathrm{mono}}/(r_{\mathrm{mono}}+c)$，右端 `agg` 的校正产额等于
    左端亮通道速率的归一化值 $r_{\mathrm{bright}}/(r_{\mathrm{bright}}+c)$。
    
    Bridge premise BR1 (yield normalization and state-role alignment): for a positive scale $c$,
    the right `ref` corrected yield equals the normalized left monomer rate
    $r_{\mathrm{mono}}/(r_{\mathrm{mono}}+c)$, and the right `agg` corrected yield equals the
    normalized left bright-channel rate $r_{\mathrm{bright}}/(r_{\mathrm{bright}}+c)$. -/
def YieldAlignment (kappa : ℝ) (mu bright : FRENKEL2.Dipole) (c : ℝ)
    (M : AIEOBS.MeasurementModel) : Prop :=
  0 < c ∧
  M.Phi AIEOBS.State.ref = normalizedYield (FRENKEL2.monomerRate kappa mu) c ∧
  M.Phi AIEOBS.State.agg = normalizedYield (FRENKEL2.radiativeRate kappa bright) c

/-- 由正辐射速率 $r_{\mathrm{ref}},r_{\mathrm{agg}}$、正标尺 $c$ 与正聚集增益 $g_{\mathrm{agg}}$
构造右端测量模型：匹配采集 $B_s=1$、参考增益 $g_{\mathrm{ref}}=1$、校正产额
$\Phi_s=r_s/(r_s+c)$。
    
    Build a right measurement model from positive radiative rates $r_{\mathrm{ref}},r_{\mathrm{agg}}$,
    positive scale $c$ and positive aggregate gain $g_{\mathrm{agg}}$: matched acquisition
    $B_s=1$, reference gain $g_{\mathrm{ref}}=1$, corrected yields $\Phi_s=r_s/(r_s+c)$. -/
def normalizedModel (rRef rAgg c gAgg : ℝ)
    (hrRef : 0 < rRef) (hrAgg : 0 < rAgg) (hc : 0 < c) (hgAgg : 0 < gAgg) :
    AIEOBS.MeasurementModel where
  B := fun _ => 1
  Phi := fun s => match s with
    | AIEOBS.State.ref => normalizedYield rRef c
    | AIEOBS.State.agg => normalizedYield rAgg c
  g := fun s => match s with
    | AIEOBS.State.ref => 1
    | AIEOBS.State.agg => gAgg
  B_pos := by
    intro s
    norm_num
  Phi_pos := by
    intro s
    cases s with
    | ref =>
        unfold normalizedYield
        exact div_pos hrRef (by linarith)
    | agg =>
        unfold normalizedYield
        exact div_pos hrAgg (by linarith)
  Phi_lt_one := by
    intro s
    cases s with
    | ref =>
        unfold normalizedYield
        rw [div_lt_one (by linarith : (0 : ℝ) < rRef + c)]
        linarith
    | agg =>
        unfold normalizedYield
        rw [div_lt_one (by linarith : (0 : ℝ) < rAgg + c)]
        linarith
  g_pos := by
    intro s
    cases s with
    | ref => norm_num
    | agg => exact hgAgg

end ChemRelation
