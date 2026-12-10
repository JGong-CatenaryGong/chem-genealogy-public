/-
  ChemRelation — primary declaration, compatibility boundary, regime limit and
  concrete witnesses for the relation between
  TH-000027 "Fluorescence-Phosphorescence" (荧光与磷光) v3 and
  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation" v3.

  The endpoints are NOT equivalent theories and neither implies the other:
  the left card explicitly does not predict rate constants, while the right
  card estimates the radiative rate of the fluorescent singlet transition and
  says nothing about the triplet manifold.  Inside the explicitly declared
  candidate space (a two-state S₁/T₁ scheme whose fluorescence rate constant is
  the Strickler–Berg rate of a finite constant-moment band) and under the
  explicit hypothesis `ChemRelation.bridgePremise`, the two interfaces are
  strictly composable: the right band identity feeds the left branching
  formulas, giving spectroscopic expressions for $\Phi_F$, $\Phi_P$ and
  $\Phi_P/\Phi_F$, and the right lifetime clause transports to S₁.

  【中文】两端不是等价理论，也互不蕴含：左端卡片明确声明不预测速率常数，
  右端卡片估计荧光单重态跃迁的辐射速率、对三重态流形不作任何陈述。在明确
  声明的候选空间（荧光速率常数取为有限恒定矩带的 Strickler–Berg 速率的
  两态 S₁/T₁ 方案）与显式桥前提 `ChemRelation.bridgePremise` 下，两端接口
  可严格组合：右端带恒等式喂入左端分支比公式，给出 $\Phi_F$、$\Phi_P$ 与
  $\Phi_P/\Phi_F$ 的光谱表达式，右端寿命条款传输到 S₁。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

namespace ChemRelation

open scoped BigOperators

/-- 【中文】**主关系陈述**：在显式桥前提（B1 速率等同、B2 非辐射等同、
B3 右端适用条件）下：
  1. 左端荧光产率等于右端产率函数在桥带速率处的取值（定义层映射 + B1/B2）；
  2. $\Phi_F=k_r^{SB}/(k_r^{SB}+k_{ISC}+k_{IC})$（显式光谱公式）；
  3. $\Phi_P=(k_{ISC}/(k_r^{SB}+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$；
  4. 主结论 $\Phi_P/\Phi_F=(k_{ISC}/k_r^{SB})(k_P/(k_P+k_{NR}))$（左端主定理
     `FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield` + B1）；
  5. 桥带速率等于各分量 `SB.lineRate` 之和（右端主定理
     `SB.bandRate_eq_sum_lineRates`）；
  6. $\tau_{S_1}=$ `SB.observedLifetime` 且 $\Phi_F=k_r^{SB}\tau_{S_1}$（右端
     `SB.fluorescenceYield_eq_rate_mul_lifetime`）；
  7. 桥带速率为正（右端 `SB.bandRate_pos`）；
  8. $k_{nr}>0\Rightarrow\tau_{S_1}<\tau_0$，且 $\tau_{S_1}=\tau_0\iff k_{nr}=0$
     （右端寿命条款）。

[English] **Primary relation statement**: under the explicit bridge premise
(B1 rate identification, B2 nonradiative identification, B3 right applicability):
  1. the left fluorescence yield equals the right yield function at the bridged
     band rate (definitional mapping + B1/B2);
  2. $\Phi_F=k_r^{SB}/(k_r^{SB}+k_{ISC}+k_{IC})$ (explicit spectroscopic formula);
  3. $\Phi_P=(k_{ISC}/(k_r^{SB}+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$;
  4. the main conclusion $\Phi_P/\Phi_F=(k_{ISC}/k_r^{SB})(k_P/(k_P+k_{NR}))$
     (left main theorem
     `FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield` + B1);
  5. the bridged band rate equals the sum of the component `SB.lineRate`s
     (right main theorem `SB.bandRate_eq_sum_lineRates`);
  6. $\tau_{S_1}=$ `SB.observedLifetime` and $\Phi_F=k_r^{SB}\tau_{S_1}$ (right
     `SB.fluorescenceYield_eq_rate_mul_lifetime`);
  7. the bridged band rate is positive (right `SB.bandRate_pos`);
  8. $k_{nr}>0\Rightarrow\tau_{S_1}<\tau_0$ and
     $\tau_{S_1}=\tau_0\iff k_{nr}=0$ (right lifetime clause). -/
def ResultStatement {N : ℕ} (L : FluorPhos.LevelScheme) (kappa n gl gu knr : ℝ)
    (nu eps : Fin N → ℝ) : Prop :=
  bridgePremise L kappa n gl gu knr nu eps →
    L.fluorescenceYield = SB.fluorescenceYield (bridgedRate kappa n gl gu nu eps) knr ∧
    L.fluorescenceYield =
      bridgedRate kappa n gl gu nu eps /
        (bridgedRate kappa n gl gu nu eps + L.kISC + L.kIC) ∧
    L.phosphorescenceYield =
      (L.kISC / (bridgedRate kappa n gl gu nu eps + L.kISC + L.kIC)) *
        (L.kP / (L.kP + L.kNR)) ∧
    L.yieldRatio =
      (L.kISC / bridgedRate kappa n gl gu nu eps) * (L.kP / (L.kP + L.kNR)) ∧
    bridgedRate kappa n gl gu nu eps = ∑ i, SB.lineRate kappa n gl gu (eps i) (nu i) ∧
    s1Lifetime L = SB.observedLifetime (bridgedRate kappa n gl gu nu eps) knr ∧
    L.fluorescenceYield = bridgedRate kappa n gl gu nu eps * s1Lifetime L ∧
    0 < bridgedRate kappa n gl gu nu eps ∧
    (0 < knr → s1Lifetime L < SB.radiativeLifetime (bridgedRate kappa n gl gu nu eps)) ∧
    (s1Lifetime L = SB.radiativeLifetime (bridgedRate kappa n gl gu nu eps) ↔ knr = 0)

/-- 【中文】**主声明**：组合两端已接受接口得到的严格条件组合结论。
[English] **Primary declaration**: the strict conditional-composition result
obtained by composing the two accepted interfaces. -/
theorem Result {N : ℕ} (L : FluorPhos.LevelScheme) (kappa n gl gu knr : ℝ)
    (nu eps : Fin N → ℝ) : ResultStatement L kappa n gl gu knr nu eps := by
  intro hb
  exact ⟨composed_fluorescenceYield hb,
    composed_fluorescenceYield_formula hb,
    composed_phosphorescenceYield hb,
    composed_yieldRatio hb,
    bridgedRate_eq_sum_lineRates hb,
    composed_s1Lifetime hb,
    composed_yield_eq_rate_mul_lifetime hb,
    bridgedRate_pos hb,
    composed_lifetime_lt hb,
    composed_lifetime_eq_iff hb⟩

/-! ## Compatibility boundary and load-bearing bridge -/

/-- 【中文】**相容性边界引理**：若左端荧光速率常数不等于桥带速率
（B1 失效），桥前提不可满足；关系结论只在 B1 成立的兼容交集内成立。
[English] **Compatibility boundary lemma**: if the left fluorescence rate
constant differs from the bridged band rate (B1 fails), the bridge premise is
unsatisfiable; the relation holds only in the compatible intersection where B1
holds. -/
theorem BridgeBoundary {N : ℕ} (L : FluorPhos.LevelScheme) (kappa n gl gu knr : ℝ)
    (nu eps : Fin N → ℝ)
    (hne : L.kF ≠ bridgedRate kappa n gl gu nu eps) :
    ¬ bridgePremise L kappa n gl gu knr nu eps := by
  intro hb
  exact hne (bridge_kF hb)

/-- 【中文】**桥前提实质性陈述**：存在一个满足左端全部假设、且满足除 B1
外全部桥前提条款的具体模型，其左端荧光产率与组合光谱公式不同。即 B1
失效时两侧可区分，组合公式不成立。[English] **Load-bearing bridge statement**:
there is a concrete model satisfying all left assumptions and every bridge
clause except B1, whose left fluorescence yield differs from the composed
spectroscopic formula. Thus the two sides are distinguishable when B1 fails and
the composed formula does not hold. -/
def BridgeLoadBearingStatement : Prop :=
  ∃ (L : FluorPhos.LevelScheme) (kappa n gl gu knr : ℝ) (nu eps : Fin 2 → ℝ),
    (0 < 2) ∧
    (∀ i, 0 < nu i) ∧
    SB.ConstantTransitionMoment eps ∧
    (∀ i, 0 < eps i) ∧
    0 < kappa ∧ 0 < n ∧ 0 < gl ∧ 0 < gu ∧
    knr = s1NonradiativeRate L ∧
    L.kF ≠ bridgedRate kappa n gl gu nu eps ∧
    L.fluorescenceYield ≠
      SB.fluorescenceYield (bridgedRate kappa n gl gu nu eps) knr

/-- 【中文】**桥前提实质性定理**（具体离桥见证）：`ChemRelation.offBridgeScheme`
（$k_F=2$）配同一见证带与 $k_{nr}=2$；$\Phi_F=1/2\ne 333396/333397$。
[English] **Load-bearing bridge theorem** (concrete off-bridge witness):
`ChemRelation.offBridgeScheme` ($k_F=2$) with the same witness band and
$k_{nr}=2$; $\Phi_F=1/2\ne 333396/333397$. -/
theorem BridgeLoadBearing : BridgeLoadBearingStatement := by
  refine ⟨offBridgeScheme, SB.kappaSB, 7 / 5, 1, 1, 2, SB.demoNu,
    fun _ => (5 : ℝ), ?_⟩
  rcases offBridge_otherClauses with ⟨hN, hnu, hm, heps, hκ, hn, hgl, hgu, hknr⟩
  refine ⟨hN, hnu, hm, heps, hκ, hn, hgl, hgu, hknr, offBridge_kF_ne, ?_⟩
  convert offBridge_yield_ne using 1
  rw [hknr]

/-! ## Regime limit: vanishing intersystem crossing -/

/-- 【中文】**极限退化陈述**：$k_{ISC}=0$ 时磷光产率与比值为零，左端荧光
产率退化为右端两通道产率 `SB.fluorescenceYield L.kF L.kIC`。
[English] **Regime-limit statement**: at $k_{ISC}=0$ the phosphorescence yield
and the ratio vanish, and the left fluorescence yield degenerates to the right
two-channel yield `SB.fluorescenceYield L.kF L.kIC`. -/
def RegimeLimitStatement (L : FluorPhos.LevelScheme) : Prop :=
  L.kISC = 0 →
    L.phosphorescenceYield = 0 ∧ L.yieldRatio = 0 ∧
      L.fluorescenceYield = SB.fluorescenceYield L.kF L.kIC

/-- 【中文】**极限退化定理**：无系间窜越极限下，两态方案退化为右端
Strickler–Berg 寿命条款所描述的两通道（辐射 + 非辐射）图像。
[English] **Regime-limit theorem**: in the no-intersystem-crossing limit the
two-state scheme degenerates to the two-channel (radiative + nonradiative)
picture described by the right Strickler–Berg lifetime clause. -/
theorem RegimeLimit (L : FluorPhos.LevelScheme) : RegimeLimitStatement L :=
  noISC_regime L

/-! ## Non-empty concrete witness -/

/-- 【中文】**非空具体见证陈述**：见证方案（$k_F=666792$、
$k_{ISC}=k_{IC}=k_P=k_{NR}=1$）与见证带（`SB.demoNu`、$\kappa=$ `SB.kappaSB`、
$n=7/5$、$g_l=g_u=1$、每分量 $g=5$、$k_{nr}=2$）满足全部桥前提；桥带速率
$666792>0$；$\Phi_F=333396/333397$、$\Phi_P=1/1333588>0$、
$\Phi_P/\Phi_F=1/1333584$；$\tau_{S_1}=1/666794<\tau_0=1/666792$。
因此主结果不是空前提下的恒真式。
[English] **Non-empty concrete witness statement**: the witness scheme
($k_F=666792$, $k_{ISC}=k_{IC}=k_P=k_{NR}=1$) and the witness band
(`SB.demoNu`, $\kappa=$ `SB.kappaSB`, $n=7/5$, $g_l=g_u=1$, per-component
$g=5$, $k_{nr}=2$) satisfy all bridge premises; the bridged rate is
$666792>0$; $\Phi_F=333396/333397$, $\Phi_P=1/1333588>0$,
$\Phi_P/\Phi_F=1/1333584$; $\tau_{S_1}=1/666794<\tau_0=1/666792$.
Hence the primary result is not vacuous. -/
def WitnessStatement : Prop :=
  bridgePremise witnessScheme SB.kappaSB (7 / 5) 1 1 2 SB.demoNu (fun _ => (5 : ℝ)) ∧
  bridgedRate SB.kappaSB (7 / 5) 1 1 SB.demoNu (fun _ => (5 : ℝ)) = 666792 ∧
  witnessScheme.fluorescenceYield = 333396 / 333397 ∧
  witnessScheme.phosphorescenceYield = 1 / 1333588 ∧
  witnessScheme.yieldRatio = 1 / 1333584 ∧
  0 < witnessScheme.phosphorescenceYield ∧
  s1Lifetime witnessScheme = 1 / 666794 ∧
  s1Lifetime witnessScheme < SB.radiativeLifetime 666792 ∧
  witnessScheme.fluorescenceYield = 666792 * s1Lifetime witnessScheme

/-- 【中文】**非空具体见证**（证明）。[English] **Non-empty concrete witness**
(proof). -/
theorem Witness : WitnessStatement := by
  rcases witness_yields with ⟨hF, hP, hR⟩
  rcases witness_lifetime with ⟨hτ, hlt, hmul⟩
  exact ⟨witness_bridgePremise, witnessBandRate_value, hF, hP, hR,
    by rw [hP]; norm_num, hτ, hlt, hmul⟩

/-- 【中文】主结果在具体见证上的实例（非空性）。
[English] Instance of the primary result on the concrete witness
(non-vacuity). -/
theorem Witness_result :
    ResultStatement witnessScheme SB.kappaSB (7 / 5) 1 1 2 SB.demoNu
      (fun _ => (5 : ℝ)) :=
  Result witnessScheme SB.kappaSB (7 / 5) 1 1 2 SB.demoNu (fun _ => (5 : ℝ))

end ChemRelation
