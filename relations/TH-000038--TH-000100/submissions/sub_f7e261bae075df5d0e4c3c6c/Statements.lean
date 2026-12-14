/-
  ChemRelation — main relation statements between

  * TH-000038 "Stern–Volmer 猝灭" (Stern–Volmer Quenching),
    `SternVolmer.sternVolmer_ratio_eq`:
    $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$, $K_{SV}=k_q/k_0$, and
    `SternVolmer.sternVolmer_lifetime_ratio_eq`, and
  * TH-000100 "Strickler–Berg 积分吸收–发射关系" (Strickler–Berg Integrated
    Absorption–Emission Relation), `SB.fluorescenceYield`,
    `SB.observedLifetime`, `SB.radiativeLifetime`,
    `SB.observedLifetime_lt_radiativeLifetime`,
    `SB.observedLifetime_eq_radiativeLifetime_iff` and `SB.bandRate_pos`,

  under the explicit bridge `ChemRelation.QuenchingBridge`
  ($k_0=k_r+k_{nr}$: the left intrinsic decay rate is the *total unquenched*
  decay rate, and a dynamic quencher adds the nonradiative channel $k_q q$).

  ## What is and is not claimed

  The two accepted cards describe different models: a single-fluorophore
  purely dynamic quenching model versus a broad-band Einstein-coefficient
  relation with a radiative lifetime and an explicit nonradiative channel.
  Neither card contains the other's parameters.  What *is* proved here is a
  **conditional composition**:

  * if $k_0=k_r+k_{nr}$ and the quencher adds $k_q q$ to the nonradiative
    rate, then the left card's $I_0/I$ is exactly the right card's
    fluorescence-yield ratio $\Phi_f(0)/\Phi_f(q)$ and exactly its
    observed-lifetime ratio $\tau(0)/\tau(q)$ (`ChemRelation.Result`);
  * the Stern–Volmer constant becomes $K_{SV}=k_q/(k_r+k_{nr})$, and the
    left lifetimes become the right card's *observed* lifetimes, not the
    radiative lifetime $1/k_r$;
  * the bridge is not optional: identifying $k_0$ with the radiative rate
    $k_r$ has the exact positive defect
    $k_q q\,k_{nr}/(k_r(k_r+k_{nr}))$ and fails concretely
    (`ChemRelation.bridge_necessity`), while at $k_{nr}=0$ the naive
    identification is recovered (`ChemRelation.yieldRatio_knr_zero`);
  * the right card's radiative rate alone does not determine the left
    response, and the left response alone does not determine the right
    radiative rate.

  No claim is made that either card implies the other unconditionally, that
  the two models are equivalent, or that static quenching, quenching-induced
  nonradiative pathways other than the pseudo-first-order channel, or the
  band shape/transition-moment hypotheses of the right card are tested here.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

/-- **主声明 `ChemRelation.Result`**（中文）：对每个显式桥
`B : QuenchingBridge`：
(1) 桥识别 $k_0=k_r+k_{nr}$；
(2) 左端卡片主恒等式 $I_0/I=1+K_{SV}q$；
(3) **条件组合**：左端 $I_0/I$ 等于右端荧光产率比 $\Phi_f(0)/\Phi_f(q)$；
(4) 该产率比等于右端实测寿命比 $\tau(0)/\tau(q)$；
(5) 该公共比值等于 $(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$；
(6) $K_{SV}=k_q/(k_r+k_{nr})$；
(7) 零猝灭剂处 $I_0/I=1$；
(8) 零猝灭剂处猝灭产率回到右端未猝灭产率；
(9) 猝灭产率为正；
(10) 左端本征寿命等于右端未猝灭**实测**寿命 $1/(k_r+k_{nr})$；
(11) 左端猝灭寿命等于右端猝灭后实测寿命 $1/(k_r+k_{nr}+k_q q)$；
(12) 左端寿命读数等于其强度比。
所有桥前提作为 `B` 的显式字段保留，不是全局公理。

**Main declaration `ChemRelation.Result`.** For every explicit bridge
`B : QuenchingBridge`:
(1) the bridge identification $k_0=k_r+k_{nr}$;
(2) the left card's main identity $I_0/I=1+K_{SV}q$;
(3) **conditional composition**: the left $I_0/I$ equals the right
fluorescence-yield ratio $\Phi_f(0)/\Phi_f(q)$;
(4) that yield ratio equals the right observed-lifetime ratio
$\tau(0)/\tau(q)$;
(5) the common ratio equals $(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$;
(6) $K_{SV}=k_q/(k_r+k_{nr})$;
(7) at zero quencher $I_0/I=1$;
(8) at zero quencher the quenched yield returns to the right unquenched
yield;
(9) the quenched yield is positive;
(10) the left intrinsic lifetime equals the right *observed* unquenched
lifetime $1/(k_r+k_{nr})$;
(11) the left quenched lifetime equals the right observed quenched lifetime
$1/(k_r+k_{nr}+k_q q)$;
(12) the left lifetime reading equals the left intensity ratio.
Every bridge premise is kept as an explicit field of `B`, not a global
axiom. -/
theorem Result (B : QuenchingBridge) :
    (B.k0 = B.kr + B.knr) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq B.q
        = 1 + SternVolmer.sternVolmerConstant B.k0 B.kq * B.q) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq B.q
        = yieldRatio B.kr B.knr B.kq B.q) ∧
      (yieldRatio B.kr B.knr B.kq B.q
        = observedLifetimeRatio B.kr B.knr B.kq B.q) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq B.q
        = (B.kr + B.knr + B.kq * B.q) / (B.kr + B.knr)) ∧
      (SternVolmer.sternVolmerConstant B.k0 B.kq = B.kq / (B.kr + B.knr)) ∧
      (SternVolmer.sternVolmerRatio B.k0 B.kq 0 = 1) ∧
      (quenchedFluorescenceYield B.kr B.knr B.kq 0
        = SB.fluorescenceYield B.kr B.knr) ∧
      (0 < quenchedFluorescenceYield B.kr B.knr B.kq B.q) ∧
      (SternVolmer.intrinsicLifetime B.k0 = SB.observedLifetime B.kr B.knr) ∧
      (SternVolmer.quenchedLifetime B.k0 B.kq B.q
        = SB.observedLifetime B.kr (B.knr + B.kq * B.q)) ∧
      (SternVolmer.lifetimeRatio B.k0 B.kq B.q
        = SternVolmer.sternVolmerRatio B.k0 B.kq B.q) := by
  refine ⟨B.k0_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SternVolmer.sternVolmer_ratio_eq B.k0 B.kq B.q (bridge_k0_ne_zero B)
  · exact bridge_agreement B
  · exact yieldRatio_eq_observedLifetimeRatio B.kr B.knr B.kq B.q
      B.kr_pos B.knr_nonneg B.kq_nonneg B.q_nonneg
  · rw [bridge_agreement B, yieldRatio_eq B.kr B.knr B.kq B.q
      B.kr_pos B.knr_nonneg B.kq_nonneg B.q_nonneg]
  · exact bridge_constant_eq B
  · exact SternVolmer.sternVolmer_intercept B.k0 B.kq (bridge_k0_ne_zero B)
  · exact quenchedFluorescenceYield_zero B.kr B.knr B.kq
  · exact quenchedFluorescenceYield_pos B.kr B.knr B.kq B.q
      B.kr_pos B.knr_nonneg B.kq_nonneg B.q_nonneg
  · exact bridge_intrinsicLifetime_eq_observed B
  · exact bridge_quenchedLifetime_eq_observed B
  · exact bridge_lifetimeRatio_eq_ratio B

/-- **桥的必要性 / 可区分性**（中文）：组合不是无条件的。
(i) 存在正参数使朴素 $k_0=k_r$ 的 Stern–Volmer 比值严格大于右端产率比
（精确缺陷见 `sternVolmer_naive_defect`）；
(ii) 右端辐射速率不能确定左端响应：存在共享 $k_r$ 但 $k_{nr}$ 不同、因而
Stern–Volmer 常数不同的两个体系；
(iii) 左端响应不能确定右端辐射速率：两个体系共享 $k_0=2$、因此共享全部
Stern–Volmer 比值，但辐射寿命 $1$ 与 $1/2$ 不同；
(iv) 具体反例：$k_r=k_{nr}=k_q=q=1$ 时朴素 $k_0=k_r$ 给出 $2\ne3/2$；
(v) 无辐射通道极限：$k_{nr}=0$ 时朴素识别重新成立。

**Bridge necessity / distinguishability.** The composition is not
unconditional.  (i) There are positive parameters for which the naive
$k_0=k_r$ Stern–Volmer ratio strictly exceeds the right yield ratio (exact
defect in `sternVolmer_naive_defect`); (ii) the right radiative rate does not
determine the left response: two systems sharing $k_r$ but differing in
$k_{nr}$ have different Stern–Volmer constants; (iii) the left response does
not determine the right radiative rate: two systems sharing $k_0=2$, hence all
Stern–Volmer ratios, have radiative lifetimes $1$ versus $1/2$; (iv) concrete
counterexample: for $k_r=k_{nr}=k_q=q=1$ the naive $k_0=k_r$ gives $2\ne3/2$;
(v) vanishing-nonradiative-channel limit: at $k_{nr}=0$ the naive
identification holds again. -/
theorem bridge_necessity :
    (∃ (kr knr kq q : ℝ), 0 < kr ∧ 0 < knr ∧ 0 < kq ∧ 0 < q ∧
        yieldRatio kr knr kq q < SternVolmer.sternVolmerRatio kr kq q) ∧
      (∃ (kr knr₁ knr₂ kq : ℝ), 0 < kr ∧ 0 ≤ knr₁ ∧ 0 ≤ knr₂ ∧
        knr₁ ≠ knr₂ ∧
        SternVolmer.sternVolmerConstant (kr + knr₁) kq ≠
          SternVolmer.sternVolmerConstant (kr + knr₂) kq) ∧
      (SternVolmer.sternVolmerRatio (1 + 1) 1 1 =
          SternVolmer.sternVolmerRatio (2 + 0) 1 1 ∧
        SB.radiativeLifetime 1 ≠ SB.radiativeLifetime 2) ∧
      (SternVolmer.sternVolmerRatio 1 1 1 ≠ yieldRatio 1 1 1 1) ∧
      (yieldRatio 1 0 1 1 = SternVolmer.sternVolmerRatio 1 1 1) := by
  refine ⟨⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      naive_k0_eq_kr_lt 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)⟩,
    sbRadiativeRate_not_determine_sternVolmer,
    ⟨sternVolmer_not_determine_sbRadiativeRate.1,
      sternVolmer_not_determine_sbRadiativeRate.2.1⟩,
    naive_k0_eq_kr_fails,
    yieldRatio_knr_zero 1 1 1 (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## Concrete non-empty witnesses / 具体非空见证 -/

namespace Examples

/-- 见证桥（中文）：$k_r=1$、$k_{nr}=1$、$k_q=1$、$q=1$ 的规范桥，
$k_0=2$。
    Witness bridge: the canonical bridge at $k_r=1$, $k_{nr}=1$, $k_q=1$,
    $q=1$, with $k_0=2$. -/
noncomputable def witnessBridge : QuenchingBridge :=
  canonicalBridge 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- 左端 $I_0/I$（中文）：$k_0=2$、$k_q=1$、$q=1$ 处 $I_0/I=3/2$。
    Left $I_0/I$: at $k_0=2$, $k_q=1$, $q=1$, $I_0/I=3/2$. -/
theorem witness_ratio : SternVolmer.sternVolmerRatio 2 1 1 = 3 / 2 := by
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]

/-- 右端产率比（中文）：$\Phi_f(0)/\Phi_f(1)=3/2$，其中
$k_r=1$、$k_{nr}=1$、$k_q=1$。
    Right yield ratio: $\Phi_f(0)/\Phi_f(1)=3/2$ for $k_r=1$, $k_{nr}=1$,
    $k_q=1$. -/
theorem witness_yieldRatio : yieldRatio 1 1 1 1 = 3 / 2 := by
  norm_num [yieldRatio, quenchedFluorescenceYield, quenchedNonradiativeRate,
    SB.fluorescenceYield]

/-- 右端猝灭产率（中文）：$\Phi_f(1)=1/3$。
    Right quenched yield: $\Phi_f(1)=1/3$. -/
theorem witness_quenchedYield : quenchedFluorescenceYield 1 1 1 1 = 1 / 3 := by
  norm_num [quenchedFluorescenceYield, quenchedNonradiativeRate,
    SB.fluorescenceYield]

/-- 右端实测寿命比（中文）：$\tau(0)/\tau(1)=(1/2)/(1/3)=3/2$。
    Right observed-lifetime ratio: $\tau(0)/\tau(1)=(1/2)/(1/3)=3/2$. -/
theorem witness_observedLifetimeRatio : observedLifetimeRatio 1 1 1 1 = 3 / 2 := by
  norm_num [observedLifetimeRatio, quenchedNonradiativeRate, SB.observedLifetime]

/-- 主声明在见证桥上的实例化（中文）：左端 $I_0/I$、右端产率比与左端寿命
读数都等于 $3/2$；左端本征寿命等于右端未猝灭实测寿命 $1/2$。
    Instantiation of the main declaration on the witness bridge: the left
    $I_0/I$, the right yield ratio and the left lifetime reading all equal
    $3/2$; the left intrinsic lifetime equals the right observed unquenched
    lifetime $1/2$. -/
theorem witness_Result :
    SternVolmer.sternVolmerRatio witnessBridge.k0 witnessBridge.kq witnessBridge.q
        = 3 / 2 ∧
      yieldRatio witnessBridge.kr witnessBridge.knr witnessBridge.kq witnessBridge.q
        = 3 / 2 ∧
      SternVolmer.lifetimeRatio witnessBridge.k0 witnessBridge.kq witnessBridge.q
        = 3 / 2 ∧
      SternVolmer.intrinsicLifetime witnessBridge.k0
        = SB.observedLifetime witnessBridge.kr witnessBridge.knr := by
  refine ⟨?_, ?_, ?_, bridge_intrinsicLifetime_eq_observed witnessBridge⟩
  · norm_num [witnessBridge, canonicalBridge, SternVolmer.sternVolmerRatio,
      SternVolmer.totalDecayRate]
  · norm_num [witnessBridge, canonicalBridge, yieldRatio, quenchedFluorescenceYield,
      quenchedNonradiativeRate, SB.fluorescenceYield]
  · norm_num [witnessBridge, canonicalBridge, SternVolmer.lifetimeRatio,
      SternVolmer.intrinsicLifetime, SternVolmer.quenchedLifetime,
      SternVolmer.totalDecayRate]

/-- 谱带见证桥（中文）：右端辐射速率由 Strickler–Berg 示例带的
`SB.bandRate` 给出，其正性来自 `SB.bandRate_pos`。这里 $k_{nr}=0$，
$k_q=q=1$，因此该见证同时落在 $k_{nr}=0$ 的极限内。
    Band witness bridge: the right radiative rate is supplied by `SB.bandRate`
    of the Strickler–Berg demo band, with positivity from `SB.bandRate_pos`.
    Here $k_{nr}=0$ and $k_q=q=1$, so the witness also lies in the
    $k_{nr}=0$ regime. -/
noncomputable def demoBandBridge : QuenchingBridge :=
  bandBridge (N := 2) (hN := by norm_num) (nu := SB.demoNu)
    (hnu := SB.demoNu_pos) (g := 1) (kappa := SB.kappaSB) (n := 7 / 5)
    (gl := 1) (gu := 1) (knr := 0) (kq := 1) (q := 1)
    (hg := by norm_num) (hκ := SB.kappaSB_pos) (hn := by norm_num)
    (hgl := by norm_num) (hgu := by norm_num) (hknr := by norm_num)
    (hkq := by norm_num) (hq := by norm_num)

/-- 谱带见证桥的辐射速率严格为正（中文）。
    The band witness bridge has strictly positive radiative rate. -/
theorem demoBandBridge_kr_pos : 0 < demoBandBridge.kr :=
  demoBandBridge.kr_pos

/-- 谱带见证桥的主一致性（中文）：在由右端谱带公式给出的 $k_r$ 下，
左端 $I_0/I$ 等于右端产率比。
    Main agreement of the band witness bridge: with $k_r$ supplied by the
    right band formula, the left $I_0/I$ equals the right yield ratio. -/
theorem demoBandBridge_agreement :
    SternVolmer.sternVolmerRatio demoBandBridge.k0 demoBandBridge.kq
        demoBandBridge.q
      = yieldRatio demoBandBridge.kr demoBandBridge.knr demoBandBridge.kq
        demoBandBridge.q :=
  bridge_agreement demoBandBridge

/-- 谱带见证桥落在无辐射通道极限内（中文）：$k_{nr}=0$，故其 $k_0$ 等于
右端辐射速率。
    The band witness bridge lies in the vanishing-nonradiative limit:
    $k_{nr}=0$, so its $k_0$ equals the right radiative rate. -/
theorem demoBandBridge_knr_zero : demoBandBridge.k0 = demoBandBridge.kr := by
  have h : demoBandBridge.knr = 0 := rfl
  rw [demoBandBridge.k0_eq, h, add_zero]

end Examples

end ChemRelation
