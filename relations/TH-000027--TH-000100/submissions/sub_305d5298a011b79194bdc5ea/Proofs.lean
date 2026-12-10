/-
  ChemRelation — supporting proofs of the bridge between
  TH-000027 "Fluorescence-Phosphorescence" (荧光与磷光) v3 and
  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation" v3.

  All lemmas below compose accepted declarations of BOTH endpoints; nothing is
  axiomatic.  In particular the left
  `FluorPhos.LevelScheme.fluorescenceYield_eq`,
  `FluorPhos.LevelScheme.phosphorescenceYield_eq`,
  `FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`,
  `FluorPhos.LevelScheme.yieldRatio_eq` and the right
  `SB.bandRate_eq_sum_lineRates`, `SB.bandRate_pos`,
  `SB.fluorescenceYield_eq_rate_mul_lifetime`,
  `SB.observedLifetime_lt_radiativeLifetime`,
  `SB.observedLifetime_eq_radiativeLifetime_iff`,
  `SB.bandRate_eq_sum_lineRates_constFun`, `SB.demoNu_pos`, `SB.kappaSB_pos`
  are used by name.

  【中文】以下引理全部组合两端已接受的声明，没有引入公理。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ChemRelation

open scoped BigOperators

/-! ## The definitional layer of the symbol mapping -/

/-- 【中文】符号映射的定义层：左端荧光产率（左端
`FluorPhos.LevelScheme.fluorescenceYield_eq`）在映射 $k_r\mapsto k_F$、
$k_{nr}\mapsto k_{ISC}+k_{IC}$ 下等于右端荧光产率 `SB.fluorescenceYield`。
两侧都把产率定义为分支比，故此等式是定义层结论；实质内容来自 B1 与右端
带恒等式。[English] Definitional layer of the symbol mapping: the left
fluorescence yield (left `FluorPhos.LevelScheme.fluorescenceYield_eq`) equals the
right `SB.fluorescenceYield` under the mapping $k_r\mapsto k_F$,
$k_{nr}\mapsto k_{ISC}+k_{IC}$. Both sides define the yield as a branching
ratio, so this equality is definitional; the substantive content comes from B1
and the right band identity. -/
theorem fluorescenceYield_eq_SB (L : FluorPhos.LevelScheme) :
    L.fluorescenceYield = SB.fluorescenceYield L.kF (s1NonradiativeRate L) := by
  rw [L.fluorescenceYield_eq, SB.fluorescenceYield, s1NonradiativeRate]
  rw [show L.kF + (L.kISC + L.kIC) = L.kF + L.kISC + L.kIC by ring]

/-- 【中文】桥侧 S₁ 实测寿命等于右端实测寿命（右端 `SB.observedLifetime`
的定义）：$(k_F+k_{ISC}+k_{IC})^{-1}=(k_r+k_{nr})^{-1}$ 在同一映射下。
[English] The bridge-side observed S₁ lifetime equals the right observed
lifetime (definition of right `SB.observedLifetime`):
$(k_F+k_{ISC}+k_{IC})^{-1}=(k_r+k_{nr})^{-1}$ under the same mapping. -/
theorem s1Lifetime_eq_SB (L : FluorPhos.LevelScheme) :
    s1Lifetime L = SB.observedLifetime L.kF (s1NonradiativeRate L) := by
  unfold s1Lifetime SB.observedLifetime s1NonradiativeRate FluorPhos.LevelScheme.s1Total
  congr 1
  ring

/-! ## Bridge projections -/

/-- 【中文】桥前提的右端适用条件（B3）：分量数、正波数、恒定矩、正带积分
与正参数。[English] The right applicability conditions (B3) of the bridge
premise: component count, positive wavenumbers, constant moment, positive band
integrals and positive parameters. -/
theorem bridge_bandConditions {N : ℕ} {L : FluorPhos.LevelScheme} {kappa n gl gu knr : ℝ}
    {nu eps : Fin N → ℝ} (hb : bridgePremise L kappa n gl gu knr nu eps) :
    0 < N ∧ (∀ i, 0 < nu i) ∧ SB.ConstantTransitionMoment eps ∧ (∀ i, 0 < eps i) ∧
      0 < kappa ∧ 0 < n ∧ 0 < gl ∧ 0 < gu := by
  rcases hb with ⟨hN, hnu, hm, heps, hκ, hn, hgl, hgu, _, _⟩
  exact ⟨hN, hnu, hm, heps, hκ, hn, hgl, hgu⟩

/-- 【中文】B2：右端非辐射参数等于 S₁ 总非辐射速率。
[English] B2: the right nonradiative parameter equals the total S₁ nonradiative
rate. -/
theorem bridge_knr {N : ℕ} {L : FluorPhos.LevelScheme} {kappa n gl gu knr : ℝ}
    {nu eps : Fin N → ℝ} (hb : bridgePremise L kappa n gl gu knr nu eps) :
    knr = s1NonradiativeRate L := by
  rcases hb with ⟨_, _, _, _, _, _, _, _, hknr, _⟩
  exact hknr

/-- 【中文】B1：左端荧光速率常数等于桥带速率。
[English] B1: the left fluorescence rate constant equals the bridged band
rate. -/
theorem bridge_kF {N : ℕ} {L : FluorPhos.LevelScheme} {kappa n gl gu knr : ℝ}
    {nu eps : Fin N → ℝ} (hb : bridgePremise L kappa n gl gu knr nu eps) :
    L.kF = bridgedRate kappa n gl gu nu eps := by
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, hkF⟩
  exact hkF

/-! ## Composing the right endpoint's substantive theorems with the bridge -/

/-- 【中文】右端 `SB.bandRate_pos` 在桥带上的实例：桥带速率严格为正。
[English] Instance of the right `SB.bandRate_pos` on the bridged band: the
bridged band rate is strictly positive. -/
theorem bridgedRate_pos {N : ℕ} {L : FluorPhos.LevelScheme} {kappa n gl gu knr : ℝ}
    {nu eps : Fin N → ℝ} (hb : bridgePremise L kappa n gl gu knr nu eps) :
    0 < bridgedRate kappa n gl gu nu eps := by
  rcases hb with ⟨hN, hnu, _, heps, hκ, hn, hgl, hgu, _, _⟩
  exact SB.bandRate_pos hN hnu heps hκ hn hgl hgu

/-- 【中文】右端主定理 `SB.bandRate_eq_sum_lineRates`（带恒等式）在桥带上的
实例：桥带速率等于各振动分量 `SB.lineRate` 之和。这是组合的实质内容——
左端产率公式中的 $k_F$ 被右端 Einstein 线速率之和替代。
[English] Instance of the right main theorem `SB.bandRate_eq_sum_lineRates`
(the band identity) on the bridged band: the bridged rate equals the sum of the
component `SB.lineRate`s. This is the substantive content of the composition —
the $k_F$ of the left yield formulas is replaced by the sum of the right
Einstein line rates. -/
theorem bridgedRate_eq_sum_lineRates {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    bridgedRate kappa n gl gu nu eps = ∑ i, SB.lineRate kappa n gl gu (eps i) (nu i) := by
  rcases hb with ⟨hN, hnu, hm, _, _, _, _, _, _, _⟩
  exact SB.bandRate_eq_sum_lineRates hN nu hnu eps hm kappa n gl gu

/-! ## The composed yields and ratio -/

/-- 【中文】组合荧光产率：在 B1/B2 下，左端荧光产率等于右端产率函数在
桥带速率与 `knr` 处的取值。[English] Composed fluorescence yield: under B1/B2
the left fluorescence yield equals the right yield function evaluated at the
bridged band rate and `knr`. -/
theorem composed_fluorescenceYield {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    L.fluorescenceYield = SB.fluorescenceYield (bridgedRate kappa n gl gu nu eps) knr := by
  rw [fluorescenceYield_eq_SB, bridge_kF hb, ← bridge_knr hb]

/-- 【中文】组合荧光产率的显式光谱公式：
$\Phi_F=k_r^{SB}/(k_r^{SB}+k_{ISC}+k_{IC})$，其中 $k_r^{SB}$ 是桥带速率。
[English] Explicit spectroscopic formula of the composed fluorescence yield:
$\Phi_F=k_r^{SB}/(k_r^{SB}+k_{ISC}+k_{IC})$ with $k_r^{SB}$ the bridged band
rate. -/
theorem composed_fluorescenceYield_formula {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    L.fluorescenceYield =
      bridgedRate kappa n gl gu nu eps /
        (bridgedRate kappa n gl gu nu eps + L.kISC + L.kIC) := by
  rw [composed_fluorescenceYield hb, SB.fluorescenceYield, bridge_knr hb,
    s1NonradiativeRate]
  rw [show bridgedRate kappa n gl gu nu eps + (L.kISC + L.kIC) =
      bridgedRate kappa n gl gu nu eps + L.kISC + L.kIC by ring]

/-- 【中文】组合磷光产率：左端 `FluorPhos.LevelScheme.phosphorescenceYield_eq`
中的 $k_F$ 用 B1 替换为桥带速率。[English] Composed phosphorescence yield: the
$k_F$ of the left `FluorPhos.LevelScheme.phosphorescenceYield_eq` is replaced by
the bridged band rate via B1. -/
theorem composed_phosphorescenceYield {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    L.phosphorescenceYield =
      (L.kISC / (bridgedRate kappa n gl gu nu eps + L.kISC + L.kIC)) *
        (L.kP / (L.kP + L.kNR)) := by
  rw [L.phosphorescenceYield_eq, bridge_kF hb]

/-- 【中文】组合主结论：左端主定理
`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`
（公开形式 `FluorPhos.LevelScheme.yieldRatio_eq`）中的 $k_F$ 用 B1 替换：
$\Phi_P/\Phi_F=(k_{ISC}/k_r^{SB})(k_P/(k_P+k_{NR}))$。
[English] Composed main conclusion: the $k_F$ of the left main theorem
`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield` (public form
`FluorPhos.LevelScheme.yieldRatio_eq`) is replaced via B1:
$\Phi_P/\Phi_F=(k_{ISC}/k_r^{SB})(k_P/(k_P+k_{NR}))$. -/
theorem composed_yieldRatio {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    L.yieldRatio =
      (L.kISC / bridgedRate kappa n gl gu nu eps) * (L.kP / (L.kP + L.kNR)) := by
  rw [FluorPhos.LevelScheme.yieldRatio_eq, bridge_kF hb]

/-! ## The composed lifetime clause -/

/-- 【中文】组合寿命：桥侧 S₁ 实测寿命等于右端 `SB.observedLifetime` 在
桥带速率与 `knr` 处的取值。[English] Composed lifetime: the bridge-side
observed S₁ lifetime equals the right `SB.observedLifetime` evaluated at the
bridged band rate and `knr`. -/
theorem composed_s1Lifetime {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    s1Lifetime L = SB.observedLifetime (bridgedRate kappa n gl gu nu eps) knr := by
  rw [s1Lifetime_eq_SB, bridge_kF hb, ← bridge_knr hb]

/-- 【中文】组合产率–寿命关系：$\Phi_F=k_r^{SB}\,\tau_{S_1}$，由右端
`SB.fluorescenceYield_eq_rate_mul_lifetime` 与组合寿命引理得到。
[English] Composed yield–lifetime relation: $\Phi_F=k_r^{SB}\,\tau_{S_1}$,
obtained from the right `SB.fluorescenceYield_eq_rate_mul_lifetime` and the
composed lifetime lemma. -/
theorem composed_yield_eq_rate_mul_lifetime {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    L.fluorescenceYield = bridgedRate kappa n gl gu nu eps * s1Lifetime L := by
  have hpos : 0 < bridgedRate kappa n gl gu nu eps := bridgedRate_pos hb
  have hknr : knr = L.kISC + L.kIC := by
    rw [bridge_knr hb]; rfl
  have hne : bridgedRate kappa n gl gu nu eps + knr ≠ 0 := by
    rw [hknr]
    linarith [L.kISC_nonneg, L.kIC_nonneg]
  calc L.fluorescenceYield
      = SB.fluorescenceYield (bridgedRate kappa n gl gu nu eps) knr :=
        composed_fluorescenceYield hb
    _ = bridgedRate kappa n gl gu nu eps *
        SB.observedLifetime (bridgedRate kappa n gl gu nu eps) knr :=
        SB.fluorescenceYield_eq_rate_mul_lifetime hne
    _ = bridgedRate kappa n gl gu nu eps * s1Lifetime L := by
        rw [composed_s1Lifetime hb]

/-- 【中文】右端寿命告诫的组合传输：$k_{nr}>0$ 时
$\tau_{S_1}<\tau_0=1/k_r^{SB}$（右端
`SB.observedLifetime_lt_radiativeLifetime`）。[English] Transport of the right
lifetime caveat: for $k_{nr}>0$, $\tau_{S_1}<\tau_0=1/k_r^{SB}$ (right
`SB.observedLifetime_lt_radiativeLifetime`). -/
theorem composed_lifetime_lt {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) (hknr : 0 < knr) :
    s1Lifetime L < SB.radiativeLifetime (bridgedRate kappa n gl gu nu eps) := by
  rw [composed_s1Lifetime hb]
  exact SB.observedLifetime_lt_radiativeLifetime (bridgedRate_pos hb) hknr

/-- 【中文】右端等号刻画的组合传输：$\tau_{S_1}=\tau_0$ 当且仅当
$k_{nr}=0$（右端 `SB.observedLifetime_eq_radiativeLifetime_iff`）。
[English] Transport of the right equality characterisation:
$\tau_{S_1}=\tau_0$ iff $k_{nr}=0$ (right
`SB.observedLifetime_eq_radiativeLifetime_iff`). -/
theorem composed_lifetime_eq_iff {N : ℕ} {L : FluorPhos.LevelScheme}
    {kappa n gl gu knr : ℝ} {nu eps : Fin N → ℝ}
    (hb : bridgePremise L kappa n gl gu knr nu eps) :
    s1Lifetime L = SB.radiativeLifetime (bridgedRate kappa n gl gu nu eps) ↔ knr = 0 := by
  rw [composed_s1Lifetime hb]
  exact SB.observedLifetime_eq_radiativeLifetime_iff (bridgedRate_pos hb) knr

/-! ## Regime limit: vanishing intersystem crossing -/

/-- 【中文】**极限退化**：$k_{ISC}=0$ 时左端方案退化为右端的两通道
（$k_r,k_{nr}$）图像：$\Phi_P=0$、$\Phi_P/\Phi_F=0$，且
$\Phi_F=k_F/(k_F+k_{IC})$ 恰为右端 `SB.fluorescenceYield L.kF L.kIC`。
三重态 manifold 完全解耦。[English] **Regime limit**: at $k_{ISC}=0$ the left
scheme degenerates to the right two-channel ($k_r,k_{nr}$) picture:
$\Phi_P=0$, $\Phi_P/\Phi_F=0$, and $\Phi_F=k_F/(k_F+k_{IC})$ is exactly the right
`SB.fluorescenceYield L.kF L.kIC`. The triplet manifold decouples completely. -/
theorem noISC_regime (L : FluorPhos.LevelScheme) (h : L.kISC = 0) :
    L.phosphorescenceYield = 0 ∧ L.yieldRatio = 0 ∧
      L.fluorescenceYield = SB.fluorescenceYield L.kF L.kIC := by
  have hP : L.phosphorescenceYield = 0 := by
    rw [L.phosphorescenceYield_eq, h]
    simp only [zero_div, zero_mul]
  have hR : L.yieldRatio = 0 := by
    rw [FluorPhos.LevelScheme.yieldRatio_eq, h]
    simp only [zero_div, zero_mul]
  have hF : L.fluorescenceYield = SB.fluorescenceYield L.kF L.kIC := by
    rw [L.fluorescenceYield_eq, SB.fluorescenceYield, h, add_zero]
  exact ⟨hP, hR, hF⟩

/-! ## Concrete witness band: numerical value of the bridged rate -/

/-- 【中文】见证桥带速率的数值：$\kappa=$ `SB.kappaSB`、$n=7/5$、
$g_l=g_u=1$、`SB.demoNu` $=(20000,25000)\ \mathrm{cm^{-1}}$、每分量带积分
$g=5$ 时，桥带速率为 $666792\ \mathrm{s^{-1}}$。由右端
`SB.bandRate_eq_sum_lineRates_constFun` 化为两条 `SB.lineRate` 之和后数值计算。
[English] Numerical value of the witness bridged rate: with $\kappa=$
`SB.kappaSB`, $n=7/5$, $g_l=g_u=1$, `SB.demoNu` $=(20000,25000)\ \mathrm{cm^{-1}}$
and per-component band integral $g=5$, the bridged rate is
$666792\ \mathrm{s^{-1}}$. Computed via the right
`SB.bandRate_eq_sum_lineRates_constFun` as the sum of two `SB.lineRate`s. -/
theorem witnessBandRate_value :
    bridgedRate SB.kappaSB (7 / 5) 1 1 SB.demoNu (fun _ => (5 : ℝ)) = 666792 := by
  have h := SB.bandRate_eq_sum_lineRates_constFun (N := 2) (by norm_num : 0 < 2)
    SB.demoNu SB.demoNu_pos SB.kappaSB (7 / 5) 1 1 5
  simp only [bridgedRate]
  rw [h]
  simp only [SB.lineRate, SB.demoNu, Fin.sum_univ_two]
  norm_num [SB.kappaSB]

/-! ## Concrete witness level scheme -/

/-- 【中文】具体见证能级方案：$k_F=666792$（等于见证桥带速率）、
$k_{ISC}=k_{IC}=k_P=k_{NR}=1$（同一 $\mathrm{s^{-1}}$ 约定）。
[English] Concrete witness level scheme: $k_F=666792$ (equal to the witness
bridged band rate), $k_{ISC}=k_{IC}=k_P=k_{NR}=1$ (same $\mathrm{s^{-1}}$
convention). -/
noncomputable def witnessScheme : FluorPhos.LevelScheme where
  kF := 666792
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

/-- 【中文】见证桥前提：见证方案与见证带满足全部桥前提，其中
$k_{nr}=2=k_{ISC}+k_{IC}$（B2），$k_F=666792=k_r^{SB}$（B1）。
[English] Witness bridge premise: the witness scheme and band satisfy all
bridge premises, with $k_{nr}=2=k_{ISC}+k_{IC}$ (B2) and
$k_F=666792=k_r^{SB}$ (B1). -/
theorem witness_bridgePremise :
    bridgePremise witnessScheme SB.kappaSB (7 / 5) 1 1 2 SB.demoNu
      (fun _ => (5 : ℝ)) := by
  refine ⟨by norm_num, SB.demoNu_pos, ?_, ?_, SB.kappaSB_pos, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨5, fun _ => rfl⟩
  · intro i; norm_num
  · norm_num [s1NonradiativeRate, witnessScheme]
  · simpa [witnessScheme] using witnessBandRate_value.symm

/-- 【中文】见证方案的产率与比值数值：$\Phi_F=333396/333397$、
$\Phi_P=1/1333588$、$\Phi_P/\Phi_F=1/1333584$。
[English] Numerical yields and ratio of the witness scheme:
$\Phi_F=333396/333397$, $\Phi_P=1/1333588$, $\Phi_P/\Phi_F=1/1333584$. -/
theorem witness_yields :
    witnessScheme.fluorescenceYield = 333396 / 333397 ∧
      witnessScheme.phosphorescenceYield = 1 / 1333588 ∧
      witnessScheme.yieldRatio = 1 / 1333584 := by
  have hF := witnessScheme.fluorescenceYield_eq
  have hP := witnessScheme.phosphorescenceYield_eq
  have hR := FluorPhos.LevelScheme.yieldRatio_eq witnessScheme
  simp only [witnessScheme] at hF hP hR
  norm_num at hF hP hR
  exact ⟨hF, hP, hR⟩

/-- 【中文】见证寿命：$\tau_{S_1}=1/666794<\tau_0=1/666792$，且
$\Phi_F=k_r^{SB}\tau_{S_1}$。[English] Witness lifetimes:
$\tau_{S_1}=1/666794<\tau_0=1/666792$, and $\Phi_F=k_r^{SB}\tau_{S_1}$. -/
theorem witness_lifetime :
    s1Lifetime witnessScheme = 1 / 666794 ∧
      s1Lifetime witnessScheme < SB.radiativeLifetime 666792 ∧
      witnessScheme.fluorescenceYield = 666792 * s1Lifetime witnessScheme := by
  have hτ : s1Lifetime witnessScheme = 1 / 666794 := by
    simp only [s1Lifetime, FluorPhos.LevelScheme.s1Total, witnessScheme]
    norm_num
  have hlt : s1Lifetime witnessScheme < SB.radiativeLifetime 666792 := by
    rw [hτ]
    simp only [SB.radiativeLifetime]
    norm_num
  have hmul : witnessScheme.fluorescenceYield = 666792 * s1Lifetime witnessScheme := by
    rw [hτ, witness_yields.1]
    norm_num
  exact ⟨hτ, hlt, hmul⟩

/-! ## The bridge is load-bearing: a concrete off-bridge counterinstance -/

/-- 【中文】离桥方案：$k_F=2$、$k_{ISC}=k_{IC}=k_P=k_{NR}=1$。它满足左端
全部假设，但其 $k_F$ 不等于见证桥带速率，故 B1 失效。
[English] Off-bridge scheme: $k_F=2$, $k_{ISC}=k_{IC}=k_P=k_{NR}=1$. It
satisfies all left assumptions, but its $k_F$ is not the witness bridged band
rate, so B1 fails. -/
noncomputable def offBridgeScheme : FluorPhos.LevelScheme where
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

/-- 【中文】离桥方案的 $k_F$ 不等于见证桥带速率（B1 失效的数值证明）。
[English] The off-bridge $k_F$ differs from the witness bridged band rate
(numerical proof that B1 fails). -/
theorem offBridge_kF_ne :
    offBridgeScheme.kF ≠
      bridgedRate SB.kappaSB (7 / 5) 1 1 SB.demoNu (fun _ => (5 : ℝ)) := by
  rw [witnessBandRate_value]
  norm_num [offBridgeScheme]

/-- 【中文】**前提失效时的可区分性**：离桥方案满足除 B1 外的全部桥前提
（同一见证带、$k_{nr}=2=k_{ISC}+k_{IC}$），但左端荧光产率 $\Phi_F=1/2$ 与
组合光谱公式 $k_r^{SB}/(k_r^{SB}+k_{nr})=333396/333397$ 不同。因此 B1 是
实质性的：离开它，组合公式不再成立，两侧接口可区分。
[English] **Distinguishability when the premise fails**: the off-bridge scheme
satisfies every bridge premise except B1 (same witness band,
$k_{nr}=2=k_{ISC}+k_{IC}$), yet its left fluorescence yield $\Phi_F=1/2$ differs
from the composed spectroscopic formula
$k_r^{SB}/(k_r^{SB}+k_{nr})=333396/333397$. Hence B1 is load-bearing: outside it
the composed formula fails and the two interfaces are distinguishable. -/
theorem offBridge_yield_ne :
    offBridgeScheme.fluorescenceYield ≠
      SB.fluorescenceYield
        (bridgedRate SB.kappaSB (7 / 5) 1 1 SB.demoNu (fun _ => (5 : ℝ)))
        (s1NonradiativeRate offBridgeScheme) := by
  have hF : offBridgeScheme.fluorescenceYield = 1 / 2 := by
    have := offBridgeScheme.fluorescenceYield_eq
    simp only [offBridgeScheme] at this
    norm_num at this
    exact this
  rw [hF, witnessBandRate_value]
  simp only [SB.fluorescenceYield, s1NonradiativeRate, offBridgeScheme]
  norm_num

/-- 【中文】离桥方案满足除 B1 外的全部桥前提条款（B2、B3）。
[English] The off-bridge scheme satisfies all bridge-premise clauses except B1
(namely B2 and B3). -/
theorem offBridge_otherClauses :
    (0 < 2) ∧
    (∀ i, 0 < SB.demoNu i) ∧
    SB.ConstantTransitionMoment (fun _ : Fin 2 => (5 : ℝ)) ∧
    (∀ i, 0 < (fun _ : Fin 2 => (5 : ℝ)) i) ∧
    0 < SB.kappaSB ∧ 0 < (7 / 5 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
    (2 : ℝ) = s1NonradiativeRate offBridgeScheme := by
  refine ⟨by norm_num, SB.demoNu_pos, ⟨5, fun _ => rfl⟩, ?_, SB.kappaSB_pos,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · intro i; norm_num
  · norm_num [s1NonradiativeRate, offBridgeScheme]

end ChemRelation
