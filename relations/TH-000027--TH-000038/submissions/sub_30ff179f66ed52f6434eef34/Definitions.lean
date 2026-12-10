/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000027 "荧光与磷光" (Fluorescence-Phosphorescence, namespace `FluorPhos`,
    version 3), interface copy `Proofs/LeftInterface.lean`, and
  * TH-000038 "Stern–Volmer 猝灭" (Stern–Volmer Quenching, namespace
    `SternVolmer`, version 3), interface copy `Proofs/RightInterface.lean`.

  ## What is compared / 比较对象

  The left card fixes a two-state S₁/T₁ branching scheme and states the
  fluorescence yield
  $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$
  (`FluorPhos.LevelScheme.fluorescenceYield_eq`).  The right card fixes a purely
  dynamic quenching model with intrinsic decay rate $k_0\ne0$ and quenching
  rate constant $k_q$, and states
  $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$, $K_{SV}=k_q/k_0$
  (`SternVolmer.sternVolmer_ratio_eq`).

  Neither card contains the other's parameters: the left card has no quencher
  concentration and explicitly excludes bimolecular quenching from its declared
  level scheme; the right card has no triplet parameters and no phosphorescence
  channel.  This module therefore introduces only an *explicit bridge*:
  the Stern–Volmer intrinsic decay rate is identified with the total S₁ decay
  rate $k_0=k_F+k_{ISC}+k_{IC}$, and a purely dynamic quencher is assumed to add
  a pseudo-first-order channel of rate $k_q q$ to that same S₁ total rate.  The
  quenched S₁-derived yields are then the left branching ratios with the enlarged
  denominator.

  ## The bridge / 桥

  `quenchedS1Rate L kq q = L.s1Total + kq * q` is the enlarged S₁ total rate.
  `quenchedFluorescenceYield` and `quenchedPhosphorescenceYield` are the
  fluorescence and phosphorescence yields obtained from the left branching
  scheme after adding this channel.  `quenchedYieldRatio` is the unquenched /
  quenched fluorescence-yield ratio, the model counterpart of $I_0/I$.
  `QuenchingBridge` carries the identification $k_0=L.s1Total$, the
  nonnegativity of $k_q$ and $q$, and the explicit channel equation; it is an
  explicit hypothesis of every relation theorem, never a global axiom.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-! ### Quenched S₁ branching quantities / 猝灭后的 S₁ 分支量 -/

/-- 猝灭后的 S₁ 总衰变速率（中文）：$K(q)=k_F+k_{ISC}+k_{IC}+k_q q$。
    The quenched total S₁ decay rate: $K(q)=k_F+k_{ISC}+k_{IC}+k_q q$. -/
noncomputable def quenchedS1Rate (L : FluorPhos.LevelScheme) (kq q : ℝ) : ℝ :=
  L.s1Total + kq * q

/-- 存活的 S₁ 分数（中文）：$K/(K+k_q q)$，即加入猝灭通道后 S₁ 仍以原通道
衰变的比例。它是 Stern–Volmer 比值的倒数。
    Surviving S₁ fraction: $K/(K+k_q q)$, the fraction of S₁ decay that still
    proceeds through the original channels after the quenching channel is
    added.  It is the reciprocal of the Stern–Volmer ratio. -/
noncomputable def survivingS1Fraction (L : FluorPhos.LevelScheme) (kq q : ℝ) : ℝ :=
  L.s1Total / quenchedS1Rate L kq q

/-- 猝灭后的荧光产率（中文）：在左侧分支方案中把 $k_q q$ 加入 S₁ 总速率后，
荧光分支比为 $k_F/(K+k_q q)$。
    Quenched fluorescence yield: after adding $k_q q$ to the S₁ total rate in
    the left branching scheme, the fluorescence branching ratio is
    $k_F/(K+k_q q)$. -/
noncomputable def quenchedFluorescenceYield (L : FluorPhos.LevelScheme) (kq q : ℝ) : ℝ :=
  L.kF / quenchedS1Rate L kq q

/-- 猝灭后的磷光产率（中文）：S₁→T₁ 系间窜越分支比乘以 T₁ 内磷光分支比，
其中 S₁ 总速率已包含猝灭通道：
$(k_{ISC}/(K+k_q q))(k_P/(k_P+k_{NR}))$。
    Quenched phosphorescence yield: the S₁→T₁ intersystem-crossing branching
    ratio times the intra-T₁ phosphorescence branching fraction, with the
    quenching channel included in the S₁ total rate:
    $(k_{ISC}/(K+k_q q))(k_P/(k_P+k_{NR}))$. -/
noncomputable def quenchedPhosphorescenceYield (L : FluorPhos.LevelScheme) (kq q : ℝ) : ℝ :=
  (L.kISC / quenchedS1Rate L kq q) * (L.kP / (L.kP + L.kNR))

/-- 未猝灭/猝灭荧光产率之比（中文）：$\Phi_F(0)/\Phi_F(q)$，即模型中的
$I_0/I$ 对应量。
    Ratio of the unquenched to the quenched fluorescence yield,
    $\Phi_F(0)/\Phi_F(q)$, the model counterpart of $I_0/I$. -/
noncomputable def quenchedYieldRatio (L : FluorPhos.LevelScheme) (kq q : ℝ) : ℝ :=
  L.fluorescenceYield / quenchedFluorescenceYield L kq q

/-- 猝灭后的磷光/荧光产率比（中文）：
$\Phi_P(q)/\Phi_F(q)$，用于检查动态猝灭是否改变左侧卡片的标志性比值。
    Quenched phosphorescence-to-fluorescence yield ratio,
    $\Phi_P(q)/\Phi_F(q)$, used to check whether dynamic quenching changes the
    left card's headline ratio. -/
noncomputable def quenchedPhosphorescenceRatio (L : FluorPhos.LevelScheme) (kq q : ℝ) : ℝ :=
  quenchedPhosphorescenceYield L kq q / quenchedFluorescenceYield L kq q

/-! ### The explicit bridge / 显式桥 -/

/-- 显式桥 `QuenchingBridge`（中文）：携带本关系的桥前提。
`k0` 是右端卡片的本征衰变率；`k0_eq` 声明 $k_0=k_F+k_{ISC}+k_{IC}$；
`kq_nonneg` 与 `q_nonneg` 保证猝灭通道不改变 S₁ 总速率的正性；
`quench_channel` 声明猝灭只给 S₁ 总速率加上 $k_q q$。
该结构是每条关系定理的显式假设，不是全局公理。

Explicit bridge `QuenchingBridge`: carries the bridge premises of this
relation.  `k0` is the right card's intrinsic decay rate; `k0_eq` states
$k_0=k_F+k_{ISC}+k_{IC}$; `kq_nonneg` and `q_nonneg` keep the enlarged S₁ rate
positive; `quench_channel` states that dynamic quenching only adds $k_q q$ to
the S₁ total rate.  The structure is an explicit hypothesis of every relation
theorem, never a global axiom. -/
structure QuenchingBridge (L : FluorPhos.LevelScheme) where
  /-- 右端本征衰变率 $k_0$。Right-hand intrinsic decay rate $k_0$. -/
  k0 : ℝ
  /-- 右端猝灭速率常数 $k_q$。Right-hand quenching rate constant $k_q$. -/
  kq : ℝ
  /-- 猝灭剂浓度 $q$。Quencher concentration $q$. -/
  q : ℝ
  /-- 桥前提 B1：$k_0=k_F+k_{ISC}+k_{IC}=$ `L.s1Total`。
      Bridge B1: $k_0=k_F+k_{ISC}+k_{IC}=$ `L.s1Total`. -/
  k0_eq : k0 = L.s1Total
  /-- 桥前提 B2a：$k_q\ge0$。Bridge B2a: $k_q\ge0$. -/
  kq_nonneg : 0 ≤ kq
  /-- 桥前提 B2b：$q\ge0$。Bridge B2b: $q\ge0$. -/
  q_nonneg : 0 ≤ q
  /-- 桥前提 B2c：猝灭只给 S₁ 总速率加 $k_q q$，即
      $K(q)=k_0+k_q q$。Bridge B2c: quenching only adds $k_q q$ to the S₁
      total rate, $K(q)=k_0+k_q q$. -/
  quench_channel : quenchedS1Rate L kq q = k0 + kq * q

/-- 规范桥（中文）：给定 `L`、$k_q\ge0$、$q\ge0$，`canonicalBridge` 以
$k_0=$ `L.s1Total` 构造一个满足全部桥字段的 `QuenchingBridge L`。它证明桥在
非负猝灭参数上非空。
    Canonical bridge: for `L`, $k_q\ge0$ and $q\ge0$, `canonicalBridge` builds
    a `QuenchingBridge L` with $k_0=$ `L.s1Total`, satisfying every bridge
    field.  It proves that the bridge is nonempty on nonnegative quenching
    parameters. -/
noncomputable def canonicalBridge (L : FluorPhos.LevelScheme) (kq q : ℝ)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) : QuenchingBridge L where
  k0 := L.s1Total
  kq := kq
  q := q
  k0_eq := rfl
  kq_nonneg := hkq
  q_nonneg := hq
  quench_channel := rfl

/-! ### Concrete level schemes used by witnesses and failure theorems -/

/-- 方案 A（中文）：$k_F=1,k_{ISC}=1,k_{IC}=2,k_P=1,k_{NR}=1$。
$K=4$，$\Phi_F=1/4$，$\Phi_P=1/8$。
    Scheme A: $k_F=1,k_{ISC}=1,k_{IC}=2,k_P=1,k_{NR}=1$.
    $K=4$, $\Phi_F=1/4$, $\Phi_P=1/8$. -/
noncomputable def schemeA : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 2
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 方案 C（中文）：与方案 A 共享全部 S₁ 数据，但 $k_{NR}=3$，故
$K=4$、$\Phi_F=1/4$、$\Phi_P=1/16$。用于证明 Stern–Volmer 数据不能确定
磷光产率。
    Scheme C: shares all S₁ data with scheme A but has $k_{NR}=3$, hence
    $K=4$, $\Phi_F=1/4$, $\Phi_P=1/16$.  Used to show that Stern–Volmer data
    cannot determine the phosphorescence yield. -/
noncomputable def schemeC : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 2
  kP := 1
  kNR := 3
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 方案 D（中文）：$k_F=1,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=1$。
$K=2$，$\Phi_F=1/2$。
    Scheme D: $k_F=1,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=1$.
    $K=2$, $\Phi_F=1/2$. -/
noncomputable def schemeD : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 0
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 方案 E（中文）：$k_F=2,k_{ISC}=1,k_{IC}=1,k_P=1,k_{NR}=1$。
$K=4$，$\Phi_F=1/2$，与方案 D 有相同荧光产率但不同 S₁ 总速率。
    Scheme E: $k_F=2,k_{ISC}=1,k_{IC}=1,k_P=1,k_{NR}=1$.
    $K=4$, $\Phi_F=1/2$, sharing the fluorescence yield of scheme D but with a
    different S₁ total rate. -/
noncomputable def schemeE : FluorPhos.LevelScheme where
  kF := 2
  kISC := 1
  kIC := 1
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

end ChemRelation
