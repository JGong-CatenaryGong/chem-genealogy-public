/-
  ChemRelation — proofs for the relation between

  * TH-000038 (Stern–Volmer Quenching, `SternVolmer`) and
  * TH-000100 (Strickler–Berg Integrated Absorption–Emission Relation, `SB`).

  Structure of the development:

  1. Positivity/nonvanishing of the unquenched and quenched total decay rates
     $k_r+k_{nr}$ and $k_r+k_{nr}+k_q q$.
  2. The right card's own quenched fluorescence yield, its ratio to the
     unquenched yield, and the observed-lifetime ratio; both ratios equal
     $(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$.
  3. That common ratio is exactly the left card's
     `SternVolmer.sternVolmerRatio (kr+knr) kq q`; under the explicit bridge
     $k_0=k_r+k_{nr}$ this is the left card's $I_0/I$.
  4. The bridge also aligns the left lifetimes
     `SternVolmer.intrinsicLifetime`, `SternVolmer.quenchedLifetime` with the
     right card's `SB.observedLifetime`.
  5. Bridge necessity / distinguishability: the naive identification
     $k_0=k_r$ has the exact defect $k_q q\,k_{nr}/(k_r(k_r+k_{nr}))$; the
     right card's radiative rate alone does not determine the left response,
     and the left response alone does not determine the right radiative rate.
  6. Regime limit: at $k_{nr}=0$ the naive identification becomes exact.

  No forbidden proof construct is used; all theorems are closed proofs.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

/-! ### 1. Positivity and nonvanishing of the decay rates -/

/-- 未猝灭总衰变率严格为正（中文）：$k_r>0$ 且 $k_{nr}\ge0$ 时
$k_r+k_{nr}>0$。
    The unquenched total decay rate is strictly positive: for $k_r>0$ and
    $k_{nr}\ge0$, $k_r+k_{nr}>0$. -/
theorem unquenchedTotalRate_pos (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    0 < unquenchedTotalRate kr knr := by
  unfold unquenchedTotalRate
  linarith

/-- 未猝灭总衰变率非零（中文）。
    The unquenched total decay rate is nonzero. -/
theorem unquenchedTotalRate_ne_zero (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    unquenchedTotalRate kr knr ≠ 0 :=
  ne_of_gt (unquenchedTotalRate_pos kr knr hkr hknr)

/-- 猝灭后的非辐射速率非负（中文）：$k_{nr}\ge0$、$k_q\ge0$、$q\ge0$ 时
$k_{nr}+k_q q\ge0$。
    The quenched nonradiative rate is nonnegative: for $k_{nr}\ge0$,
    $k_q\ge0$, $q\ge0$, $k_{nr}+k_q q\ge0$. -/
theorem quenchedNonradiativeRate_nonneg (knr kq q : ℝ) (hknr : 0 ≤ knr)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    0 ≤ quenchedNonradiativeRate knr kq q := by
  unfold quenchedNonradiativeRate
  exact add_nonneg hknr (mul_nonneg hkq hq)

/-- 猝灭后的总衰变率严格为正（中文）：$k_r+k_{nr}+k_q q>0$。
    The quenched total decay rate is strictly positive:
    $k_r+k_{nr}+k_q q>0$. -/
theorem quenchedTotalRate_pos (kr knr kq q : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    0 < kr + quenchedNonradiativeRate knr kq q := by
  have hm : 0 ≤ kq * q := mul_nonneg hkq hq
  unfold quenchedNonradiativeRate
  linarith

/-- 猝灭后的总衰变率非零（中文）。
    The quenched total decay rate is nonzero. -/
theorem quenchedTotalRate_ne_zero (kr knr kq q : ℝ) (hkr : 0 < kr)
    (hknr : 0 ≤ knr) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    kr + quenchedNonradiativeRate knr kq q ≠ 0 :=
  ne_of_gt (quenchedTotalRate_pos kr knr kq q hkr hknr hkq hq)

/-! ### 2. The right card's yield and lifetime ratios after quenching -/

/-- 猝灭后荧光产率的展开式（中文）：
$\Phi_f(q)=k_r/(k_r+k_{nr}+k_q q)$，按右端 `SB.fluorescenceYield` 的定义。
    Unfolded quenched fluorescence yield:
    $\Phi_f(q)=k_r/(k_r+k_{nr}+k_q q)$, by the right card's definition of
    `SB.fluorescenceYield`. -/
theorem quenchedFluorescenceYield_eq (kr knr kq q : ℝ) :
    quenchedFluorescenceYield kr knr kq q = kr / (kr + knr + kq * q) := by
  unfold quenchedFluorescenceYield quenchedNonradiativeRate SB.fluorescenceYield
  rw [show kr + (knr + kq * q) = kr + knr + kq * q by ring]

/-- 猝灭后荧光产率为正（中文）：右端 `SB.fluorescenceYield_pos` 的应用。
    The quenched fluorescence yield is positive: an application of the right
    card's `SB.fluorescenceYield_pos`. -/
theorem quenchedFluorescenceYield_pos (kr knr kq q : ℝ) (hkr : 0 < kr)
    (hknr : 0 ≤ knr) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    0 < quenchedFluorescenceYield kr knr kq q := by
  unfold quenchedFluorescenceYield
  exact SB.fluorescenceYield_pos hkr
    (quenchedNonradiativeRate_nonneg knr kq q hknr hkq hq)

/-- 零猝灭剂处荧光产率回到未猝灭值（中文）：
$\Phi_f(q=0)=\Phi_f(0)$。
    At zero quencher the quenched yield returns to the unquenched value:
    $\Phi_f(q=0)=\Phi_f(0)$. -/
theorem quenchedFluorescenceYield_zero (kr knr kq : ℝ) :
    quenchedFluorescenceYield kr knr kq 0 = SB.fluorescenceYield kr knr := by
  unfold quenchedFluorescenceYield quenchedNonradiativeRate
  simp

/-- 未猝灭/猝灭荧光产率之比（中文）：
$\Phi_f(0)/\Phi_f(q)=(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$。
    Unquenched/quenched fluorescence-yield ratio:
    $\Phi_f(0)/\Phi_f(q)=(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$. -/
theorem yieldRatio_eq (kr knr kq q : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    yieldRatio kr knr kq q = (kr + knr + kq * q) / (kr + knr) := by
  have hkr0 : kr ≠ 0 := ne_of_gt hkr
  have h0 : kr + knr ≠ 0 := by
    have h : 0 < kr + knr := by linarith
    exact ne_of_gt h
  have h1 : kr + knr + kq * q ≠ 0 := by
    have hm : 0 ≤ kq * q := mul_nonneg hkq hq
    have h : 0 < kr + knr + kq * q := by linarith
    exact ne_of_gt h
  unfold yieldRatio quenchedFluorescenceYield quenchedNonradiativeRate
    SB.fluorescenceYield
  rw [show kr + (knr + kq * q) = kr + knr + kq * q by ring]
  field_simp [hkr0, h0, h1]

/-- 实测寿命之比（中文）：
$\tau(0)/\tau(q)=(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$，用右端
`SB.observedLifetime` 表示。
    Observed-lifetime ratio:
    $\tau(0)/\tau(q)=(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$, written with the right
    card's `SB.observedLifetime`. -/
theorem observedLifetimeRatio_eq (kr knr kq q : ℝ) (hkr : 0 < kr)
    (hknr : 0 ≤ knr) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    observedLifetimeRatio kr knr kq q = (kr + knr + kq * q) / (kr + knr) := by
  have h0 : kr + knr ≠ 0 := by
    have h : 0 < kr + knr := by linarith
    exact ne_of_gt h
  have h1 : kr + (knr + kq * q) ≠ 0 := by
    have hm : 0 ≤ kq * q := mul_nonneg hkq hq
    have h : 0 < kr + (knr + kq * q) := by linarith
    exact ne_of_gt h
  unfold observedLifetimeRatio quenchedNonradiativeRate SB.observedLifetime
  rw [show kr + (knr + kq * q) = kr + knr + kq * q by ring]
  field_simp [h0, h1]

/-- 右端卡片内部两种读法一致（中文）：荧光产率比等于实测寿命比，
二者都等于 $(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$。
    The right card's two readings agree: the fluorescence-yield ratio equals
    the observed-lifetime ratio, both equal
    $(k_r+k_{nr}+k_q q)/(k_r+k_{nr})$. -/
theorem yieldRatio_eq_observedLifetimeRatio (kr knr kq q : ℝ) (hkr : 0 < kr)
    (hknr : 0 ≤ knr) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    yieldRatio kr knr kq q = observedLifetimeRatio kr knr kq q := by
  rw [yieldRatio_eq kr knr kq q hkr hknr hkq hq,
    observedLifetimeRatio_eq kr knr kq q hkr hknr hkq hq]

/-! ### 3. Agreement with the left card's Stern–Volmer ratio -/

/-- 右端产率比等于左端 Stern–Volmer 比值（中文）：在识别
$k_0=k_r+k_{nr}$ 下，
$\Phi_f(0)/\Phi_f(q)=$ `SternVolmer.sternVolmerRatio (kr+knr) kq q`。
    The right yield ratio equals the left Stern–Volmer ratio: under the
    identification $k_0=k_r+k_{nr}$,
    $\Phi_f(0)/\Phi_f(q)=$ `SternVolmer.sternVolmerRatio (kr+knr) kq q`. -/
theorem yieldRatio_eq_sternVolmer (kr knr kq q : ℝ) (hkr : 0 < kr)
    (hknr : 0 ≤ knr) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    yieldRatio kr knr kq q = SternVolmer.sternVolmerRatio (kr + knr) kq q := by
  rw [yieldRatio_eq kr knr kq q hkr hknr hkq hq]
  rfl

/-- 桥下 $k_0$ 严格为正（中文）。
    Under the bridge, $k_0$ is strictly positive. -/
theorem bridge_k0_pos (B : QuenchingBridge) : 0 < B.k0 := by
  rw [B.k0_eq]
  linarith [B.kr_pos, B.knr_nonneg]

/-- 桥下 $k_0\ne0$（中文）。
    Under the bridge, $k_0\ne0$. -/
theorem bridge_k0_ne_zero (B : QuenchingBridge) : B.k0 ≠ 0 :=
  ne_of_gt (bridge_k0_pos B)

/-- 桥下总衰变率非零（中文）：$k_0+k_q q\ne0$，用于左端寿命读数。
    Under the bridge the total decay rate is nonzero, $k_0+k_q q\ne0$, as
    required by the left lifetime reading. -/
theorem bridge_totalDecayRate_ne_zero (B : QuenchingBridge) :
    SternVolmer.totalDecayRate B.k0 B.kq B.q ≠ 0 := by
  unfold SternVolmer.totalDecayRate
  rw [B.k0_eq]
  have hm : 0 ≤ B.kq * B.q := mul_nonneg B.kq_nonneg B.q_nonneg
  exact ne_of_gt (by linarith [B.kr_pos, B.knr_nonneg, hm])

/-- 桥下的一致性（中文）：右端左卡片的 $I_0/I$ 等于右端产率比
$\Phi_f(0)/\Phi_f(q)$。
    Bridge agreement: the left card's $I_0/I$ equals the right card's yield
    ratio $\Phi_f(0)/\Phi_f(q)$. -/
theorem bridge_agreement (B : QuenchingBridge) :
    SternVolmer.sternVolmerRatio B.k0 B.kq B.q =
      yieldRatio B.kr B.knr B.kq B.q := by
  rw [B.k0_eq]
  exact (yieldRatio_eq_sternVolmer B.kr B.knr B.kq B.q B.kr_pos B.knr_nonneg
    B.kq_nonneg B.q_nonneg).symm

/-- 桥下 Stern–Volmer 常数（中文）：
$K_{SV}=k_q/(k_r+k_{nr})$。
    The Stern–Volmer constant under the bridge:
    $K_{SV}=k_q/(k_r+k_{nr})$. -/
theorem bridge_constant_eq (B : QuenchingBridge) :
    SternVolmer.sternVolmerConstant B.k0 B.kq = B.kq / (B.kr + B.knr) := by
  rw [B.k0_eq]
  rfl

/-- 桥下左端本征寿命等于右端未猝灭实测寿命（中文）：
$1/k_0=1/(k_r+k_{nr})=\tau(0)$。注意它不是辐射寿命 $1/k_r$（除非
$k_{nr}=0$）。
    Under the bridge the left intrinsic lifetime equals the right card's
    observed *unquenched* lifetime, $1/k_0=1/(k_r+k_{nr})=\tau(0)$.  It is not
    the radiative lifetime $1/k_r$ unless $k_{nr}=0$. -/
theorem bridge_intrinsicLifetime_eq_observed (B : QuenchingBridge) :
    SternVolmer.intrinsicLifetime B.k0 = SB.observedLifetime B.kr B.knr := by
  rw [B.k0_eq]
  unfold SternVolmer.intrinsicLifetime SB.observedLifetime
  rw [one_div]

/-- 桥下左端猝灭寿命等于右端猝灭后实测寿命（中文）：
$1/(k_0+k_q q)=1/(k_r+k_{nr}+k_q q)=\tau(q)$。
    Under the bridge the left quenched lifetime equals the right card's
    observed lifetime at the quenched nonradiative rate,
    $1/(k_0+k_q q)=1/(k_r+k_{nr}+k_q q)=\tau(q)$. -/
theorem bridge_quenchedLifetime_eq_observed (B : QuenchingBridge) :
    SternVolmer.quenchedLifetime B.k0 B.kq B.q =
      SB.observedLifetime B.kr (B.knr + B.kq * B.q) := by
  rw [B.k0_eq]
  unfold SternVolmer.quenchedLifetime SternVolmer.totalDecayRate
    SB.observedLifetime
  rw [show B.kr + B.knr + B.kq * B.q = B.kr + (B.knr + B.kq * B.q) by ring,
    one_div]

/-- 桥下左端寿命读数等于其强度比（中文）：引用左端
`SternVolmer.sternVolmer_lifetime_ratio_eq` 与 `SternVolmer.sternVolmer_ratio_eq`。
    Under the bridge the left lifetime reading equals the left intensity
    ratio: this cites the left card's
    `SternVolmer.sternVolmer_lifetime_ratio_eq` and
    `SternVolmer.sternVolmer_ratio_eq`. -/
theorem bridge_lifetimeRatio_eq_ratio (B : QuenchingBridge) :
    SternVolmer.lifetimeRatio B.k0 B.kq B.q =
      SternVolmer.sternVolmerRatio B.k0 B.kq B.q := by
  rw [SternVolmer.sternVolmer_lifetime_ratio_eq B.k0 B.kq B.q
      (bridge_k0_ne_zero B) (bridge_totalDecayRate_ne_zero B),
    SternVolmer.sternVolmer_ratio_eq B.k0 B.kq B.q (bridge_k0_ne_zero B)]

/-! ### 4. The right card's lifetime clause under the bridge -/

/-- 桥下右端寿命告诫（中文）：若 $k_{nr}>0$，未猝灭实测寿命严格短于辐射寿命
$\tau(0)<\tau_0=k_r^{-1}$。引用右端 `SB.observedLifetime_lt_radiativeLifetime`。
    The right card's lifetime caveat under the bridge: for $k_{nr}>0$ the
    observed unquenched lifetime is strictly shorter than the radiative
    lifetime, $\tau(0)<\tau_0=k_r^{-1}$.  Cites the right card's
    `SB.observedLifetime_lt_radiativeLifetime`. -/
theorem bridge_observedLifetime_lt_radiativeLifetime (B : QuenchingBridge)
    (hknr : 0 < B.knr) :
    SB.observedLifetime B.kr B.knr < SB.radiativeLifetime B.kr :=
  SB.observedLifetime_lt_radiativeLifetime B.kr_pos hknr

/-- 桥下右端等号刻画（中文）：未猝灭实测寿命等于辐射寿命当且仅当
$k_{nr}=0$。引用右端 `SB.observedLifetime_eq_radiativeLifetime_iff`。
    The right card's equality characterisation under the bridge: the observed
    unquenched lifetime equals the radiative lifetime iff $k_{nr}=0$.  Cites
    the right card's `SB.observedLifetime_eq_radiativeLifetime_iff`. -/
theorem bridge_observedLifetime_eq_radiativeLifetime_iff (B : QuenchingBridge) :
    SB.observedLifetime B.kr B.knr = SB.radiativeLifetime B.kr ↔ B.knr = 0 :=
  SB.observedLifetime_eq_radiativeLifetime_iff B.kr_pos B.knr

/-- 桥前提必要性（中文）：左端 $k_0$ 等于右端辐射速率 $k_r$ 当且仅当
$k_{nr}=0$。因此把 $k_0$ 直接认作 $k_r$ 是一个有实质内容的额外前提，
不是定义的改写。
    Bridge-premise necessity: the left $k_0$ equals the right radiative rate
    $k_r$ iff $k_{nr}=0$.  Identifying $k_0$ with $k_r$ is therefore a
    substantive additional premise, not a definitional rewriting. -/
theorem bridge_k0_eq_kr_iff (B : QuenchingBridge) :
    B.k0 = B.kr ↔ B.knr = 0 := by
  rw [B.k0_eq]
  constructor <;> intro h <;> linarith

/-! ### 5. Bridge necessity and distinguishability -/

/-- 朴素 $k_0=k_r$ 识别的精确缺陷（中文）：若把左端本征衰变率误认作右端
辐射速率 $k_r$（忽略非辐射通道 $k_{nr}>0$），Stern–Volmer 比值与右端产率比
之差恰为
$$\frac{k_q\,q\,k_{nr}}{k_r\,(k_r+k_{nr})}>0.$$
    Exact defect of the naive identification $k_0=k_r$: if the left intrinsic
    decay rate is misidentified as the right radiative rate $k_r$ (ignoring
    $k_{nr}>0$), the Stern–Volmer ratio exceeds the right yield ratio by
    exactly
    $$\frac{k_q\,q\,k_{nr}}{k_r\,(k_r+k_{nr})}>0.$$ -/
theorem sternVolmer_naive_defect (kr knr kq q : ℝ) (hkr : 0 < kr)
    (hknr : 0 < knr) (hkq : 0 ≤ kq) (hq : 0 ≤ q) :
    SternVolmer.sternVolmerRatio kr kq q =
      yieldRatio kr knr kq q + kq * q * knr / (kr * (kr + knr)) := by
  have hkr0 : kr ≠ 0 := ne_of_gt hkr
  have h0 : kr + knr ≠ 0 := by
    have h : 0 < kr + knr := by linarith
    exact ne_of_gt h
  rw [yieldRatio_eq kr knr kq q hkr (le_of_lt hknr) hkq hq]
  unfold SternVolmer.sternVolmerRatio SternVolmer.totalDecayRate
  field_simp [hkr0, h0]
  ring

/-- 朴素 $k_0=k_r$ 识别的严格失效（中文）：在 $k_{nr}>0$、$k_q>0$、$q>0$
时，右端产率比严格小于朴素 Stern–Volmer 比值，故该识别可被区分。
    Strict failure of the naive identification $k_0=k_r$: for $k_{nr}>0$,
    $k_q>0$, $q>0$ the right yield ratio is strictly below the naive
    Stern–Volmer ratio, so the identification is distinguishable. -/
theorem naive_k0_eq_kr_lt (kr knr kq q : ℝ) (hkr : 0 < kr) (hknr : 0 < knr)
    (hkq : 0 < kq) (hq : 0 < q) :
    yieldRatio kr knr kq q < SternVolmer.sternVolmerRatio kr kq q := by
  rw [sternVolmer_naive_defect kr knr kq q hkr hknr (le_of_lt hkq) (le_of_lt hq)]
  have hpos : 0 < kq * q * knr / (kr * (kr + knr)) := by positivity
  linarith

/-- 朴素 $k_0=k_r$ 识别的具体反例（中文）：$k_r=k_{nr}=k_q=q=1$ 时，
若取 $k_0=k_r=1$，Stern–Volmer 比值为 $2$，而右端产率比为 $3/2$；二者不等。
    Concrete counterexample to the naive identification $k_0=k_r$: for
    $k_r=k_{nr}=k_q=q=1$, taking $k_0=k_r=1$ gives the Stern–Volmer ratio
    $2$, whereas the right yield ratio is $3/2$; they differ. -/
theorem naive_k0_eq_kr_fails :
    SternVolmer.sternVolmerRatio 1 1 1 ≠ yieldRatio 1 1 1 1 := by
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate,
    yieldRatio, quenchedFluorescenceYield, quenchedNonradiativeRate,
    SB.fluorescenceYield]

/-- 右端辐射速率不能确定左端响应（中文）：存在两个只相差 $k_{nr}$ 的体系，
它们有相同的 Strickler–Berg 辐射速率 $k_r$，但 Stern–Volmer 常数不同。
    The right radiative rate does not determine the left response: there are
    two systems differing only in $k_{nr}$ that share the same
    Strickler–Berg radiative rate $k_r$ but have different Stern–Volmer
    constants. -/
theorem sbRadiativeRate_not_determine_sternVolmer :
    ∃ (kr knr₁ knr₂ kq : ℝ), 0 < kr ∧ 0 ≤ knr₁ ∧ 0 ≤ knr₂ ∧
      knr₁ ≠ knr₂ ∧
      SternVolmer.sternVolmerConstant (kr + knr₁) kq ≠
        SternVolmer.sternVolmerConstant (kr + knr₂) kq := by
  refine ⟨1, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [SternVolmer.sternVolmerConstant]

/-- 左端响应不能确定右端辐射速率（中文）：两个体系共享同一个 $k_0=2$
（故对任意 $k_q,q$ 给出完全相同的 Stern–Volmer 比值），但右端辐射寿命
$1$ 与 $1/2$、未猝灭量子产率 $1/2$ 与 $1$ 都不同。
    The left response does not determine the right radiative rate: two
    systems share the same $k_0=2$ (hence give identical Stern–Volmer ratios
    for every $k_q,q$), but have different right radiative lifetimes $1$ vs
    $1/2$ and different unquenched quantum yields $1/2$ vs $1$. -/
theorem sternVolmer_not_determine_sbRadiativeRate :
    SternVolmer.sternVolmerRatio (1 + 1) 1 1 =
        SternVolmer.sternVolmerRatio (2 + 0) 1 1 ∧
      SB.radiativeLifetime 1 ≠ SB.radiativeLifetime 2 ∧
      SB.fluorescenceYield 1 1 ≠ SB.fluorescenceYield 2 0 := by
  refine ⟨by norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate], ?_, ?_⟩
  · norm_num [SB.radiativeLifetime]
  · norm_num [SB.fluorescenceYield]

/-! ### 6. Regime limit: vanishing nonradiative channel -/

/-- 无辐射通道极限（中文）：当 $k_{nr}=0$ 时，左端 $k_0=k_r$，且
右端产率比恰等于左端 Stern–Volmer 比值。这证明桥在正确极限下退化为
朴素识别，因而上文的失效确实只来自 $k_{nr}>0$。
    The vanishing-nonradiative-channel limit: at $k_{nr}=0$ the left rate is
    $k_0=k_r$ and the right yield ratio equals the left Stern–Volmer ratio.
    This proves that the bridge reduces to the naive identification in the
    correct limit, so the failure above is due precisely to $k_{nr}>0$. -/
theorem yieldRatio_knr_zero (kr kq q : ℝ) (hkr : 0 < kr) (hkq : 0 ≤ kq)
    (hq : 0 ≤ q) :
    yieldRatio kr 0 kq q = SternVolmer.sternVolmerRatio kr kq q := by
  rw [yieldRatio_eq kr 0 kq q hkr (le_refl 0) hkq hq]
  unfold SternVolmer.sternVolmerRatio SternVolmer.totalDecayRate
  ring_nf

end

end ChemRelation
