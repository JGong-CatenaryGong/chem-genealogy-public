/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000038 "Stern–Volmer 猝灭" (Stern–Volmer Quenching, namespace
    `SternVolmer`, version 3), interface copy `Proofs/LeftInterface.lean`, and
  * TH-000100 "Strickler–Berg 积分吸收–发射关系" (Strickler–Berg Integrated
    Absorption–Emission Relation, namespace `SB`, version 3), interface copy
    `Proofs/RightInterface.lean`.

  ## What is compared / 比较对象

  The left card fixes a purely dynamic quenching model with a single
  fluorophore population: the total decay rate at quencher concentration $q$
  is $k_0+k_q q$, so $I_0/I=(k_0+k_q q)/k_0=1+K_{SV}q$ with $K_{SV}=k_q/k_0$
  (`SternVolmer.sternVolmer_ratio_eq`), and the lifetime reading
  $\tau_0/\tau(q)$ obeys the same line
  (`SternVolmer.sternVolmer_lifetime_ratio_eq`).

  The right card fixes the Strickler–Berg radiative rate
  $k_r=\tau_0^{-1}=\kappa n^2\langle\tilde\nu_f^{-3}\rangle_{Av}^{-1}
  (g_l/g_u)\int\varepsilon\,d\ln\tilde\nu$ and, in its lifetime clause,
  distinguishes the *radiative* lifetime $\tau_0=k_r^{-1}$ from the
  *observed* lifetime $\tau=(k_r+k_{nr})^{-1}$ when a nonradiative channel is
  present (`SB.observedLifetime_lt_radiativeLifetime`,
  `SB.observedLifetime_eq_radiativeLifetime_iff`); it also defines the
  fluorescence quantum yield $\Phi_f=k_r/(k_r+k_{nr})$
  (`SB.fluorescenceYield`).

  ## The bridge / 桥

  Neither card contains the other's parameters, but both describe the decay
  kinetics of one fluorophore population.  The bridge identifies the left
  card's "intrinsic decay rate" $k_0$ with the right card's *total unquenched*
  decay rate $k_r+k_{nr}$ (radiative plus nonradiative), **not** with the
  radiative rate $k_r$ alone.  A purely dynamic quencher is then a
  pseudo-first-order nonradiative channel of rate $k_q q$ added to
  $k_{nr}$, i.e. the quenched nonradiative rate is $k_{nr}+k_q q$
  (`quenchedNonradiativeRate`).

  This is the physically correct identification because the left card's $k_0$
  is the *observed* unquenched decay rate $\tau_0^{-1}$ of the single
  exponential, whereas the right card explicitly warns that its radiative
  lifetime $\tau_0=k_r^{-1}$ equals the observed lifetime only when
  $k_{nr}=0$ (`SB.observedLifetime_eq_radiativeLifetime_iff`).  The
  alternative identification $k_0=k_r$ is *not* a bridge but a refutable
  premise; `ChemRelation.bridge_necessity` quantifies its exact failure.

  ## Definitions / 定义

  * `unquenchedTotalRate kr knr = kr + knr` — total unquenched decay rate;
  * `quenchedNonradiativeRate knr kq q = knr + kq * q` — quenching as an
    additional nonradiative channel;
  * `quenchedFluorescenceYield kr knr kq q` — the right card's own
    `SB.fluorescenceYield` evaluated at the enlarged nonradiative rate;
  * `yieldRatio kr knr kq q` — unquenched/quenched fluorescence-yield ratio
    $\Phi_f(0)/\Phi_f(q)$;
  * `observedLifetimeRatio kr knr kq q` — observed-lifetime ratio
    $\tau(0)/\tau(q)$;
  * `QuenchingBridge` — the explicit bridge, carrying $k_0=k_r+k_{nr}$ and
    the sign hypotheses, never a global axiom;
  * `canonicalBridge` — nonemptiness for arbitrary admissible parameters;
  * `bandBridge` — nonemptiness with $k_r$ *derived from a Strickler–Berg
    band* through `SB.bandRate`, using `SB.bandRate_pos` for positivity.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-! ### The right-card quantities evaluated after quenching / 猝灭后的右端量 -/

/-- 未猝灭的总衰变速率（中文）：$k_r+k_{nr}$，即右端卡片的辐射速率与非辐射
速率之和。它正是右端"实测寿命"的倒数 $1/\tau(0)$。
    Total unquenched decay rate: $k_r+k_{nr}$, the right card's radiative
    plus nonradiative rate.  It is the reciprocal of the right card's
    observed unquenched lifetime, $1/\tau(0)$. -/
def unquenchedTotalRate (kr knr : ℝ) : ℝ :=
  kr + knr

/-- 猝灭后的非辐射速率（中文）：把纯动态猝灭通道视为附加的非辐射通道，
$k_{nr}+k_q q$。右端卡片在存在非辐射衰减时使用实测寿命
$\tau=(k_r+k_{nr})^{-1}$；加入猝灭后其非辐射速率就是该和。
    Quenched nonradiative rate: pure dynamic quenching is an additional
    nonradiative channel, $k_{nr}+k_q q$.  The right card uses the observed
    lifetime $\tau=(k_r+k_{nr})^{-1}$ when nonradiative decay is present; after
    quenching the nonradiative rate is this sum. -/
def quenchedNonradiativeRate (knr kq q : ℝ) : ℝ :=
  knr + kq * q

/-- 猝灭后的荧光产率（中文）：直接使用右端卡片自己的
`SB.fluorescenceYield`，把非辐射速率换成 $k_{nr}+k_q q$，即
$\Phi_f(q)=k_r/(k_r+k_{nr}+k_q q)$。这是右端定义的应用，不是新定义。
    Quenched fluorescence yield: the right card's own `SB.fluorescenceYield`
    evaluated at the enlarged nonradiative rate $k_{nr}+k_q q$, i.e.
    $\Phi_f(q)=k_r/(k_r+k_{nr}+k_q q)$.  This is an application of the right
    card's definition, not a new model. -/
def quenchedFluorescenceYield (kr knr kq q : ℝ) : ℝ :=
  SB.fluorescenceYield kr (quenchedNonradiativeRate knr kq q)

/-- 未猝灭/猝灭荧光产率之比（中文）：
$\Phi_f(0)/\Phi_f(q)$，右侧卡片自身的两个量子产率之比。
    Unquenched/quenched fluorescence-yield ratio:
    $\Phi_f(0)/\Phi_f(q)$, the ratio of two quantum yields of the right card
    itself. -/
def yieldRatio (kr knr kq q : ℝ) : ℝ :=
  SB.fluorescenceYield kr knr / quenchedFluorescenceYield kr knr kq q

/-- 实测寿命之比（中文）：$\tau(0)/\tau(q)$，用右端卡片的
`SB.observedLifetime` 表示，未猝灭与猝灭后各取一次。
    Observed-lifetime ratio: $\tau(0)/\tau(q)$, written with the right card's
    `SB.observedLifetime` at zero and at the quenched nonradiative rate. -/
def observedLifetimeRatio (kr knr kq q : ℝ) : ℝ :=
  SB.observedLifetime kr knr / SB.observedLifetime kr (quenchedNonradiativeRate knr kq q)

/-! ### The explicit bridge / 显式桥 -/

/-- 显式桥 `QuenchingBridge`（中文）：携带本关系的全部桥前提。
`kr` 是右端 Strickler–Berg 辐射速率；`knr` 是非辐射速率；`kq`、`q` 是左端
猝灭速率常数与猝灭剂浓度；`k0` 是左端本征衰变率。核心桥前提 `k0_eq`
声明 $k_0=k_r+k_{nr}$（未猝灭的**总**衰变率），而不是 $k_0=k_r$。
`kr_pos`、`knr_nonneg`、`kq_nonneg`、`q_nonneg` 保证所有速率、浓度与
右端产率/寿命的非零性。该结构是每条关系定理的显式假设，不是全局公理。

    Explicit bridge `QuenchingBridge`: carries every bridge premise of this
    relation.  `kr` is the right Strickler–Berg radiative rate; `knr` the
    nonradiative rate; `kq`, `q` the left quenching rate constant and
    quencher concentration; `k0` the left intrinsic decay rate.  The core
    bridge premise `k0_eq` states $k_0=k_r+k_{nr}$ (the total *unquenched*
    decay rate), not $k_0=k_r$.  `kr_pos`, `knr_nonneg`, `kq_nonneg`,
    `q_nonneg` keep all rates, concentrations and right-card yields/lifetimes
    nonzero.  The structure is an explicit hypothesis of every relation
    theorem, never a global axiom. -/
structure QuenchingBridge where
  /-- 右端辐射速率 $k_r$。Right radiative rate $k_r$. -/
  kr : ℝ
  /-- 非辐射速率常数 $k_{nr}$。Nonradiative rate constant $k_{nr}$. -/
  knr : ℝ
  /-- 左端猝灭速率常数 $k_q$。Left quenching rate constant $k_q$. -/
  kq : ℝ
  /-- 左端猝灭剂浓度 $q$。Left quencher concentration $q$. -/
  q : ℝ
  /-- 左端本征衰变率 $k_0$。Left intrinsic decay rate $k_0$. -/
  k0 : ℝ
  /-- $k_r>0$：右端辐射速率严格为正（由 `SB.bandRate_pos` 等提供）。
      $k_r>0$: the right radiative rate is strictly positive (supplied, e.g.,
      by `SB.bandRate_pos`). -/
  kr_pos : 0 < kr
  /-- $k_{nr}\ge 0$。$k_{nr}\ge 0$. -/
  knr_nonneg : 0 ≤ knr
  /-- $k_q\ge 0$。$k_q\ge 0$. -/
  kq_nonneg : 0 ≤ kq
  /-- $q\ge 0$。$q\ge 0$. -/
  q_nonneg : 0 ≤ q
  /-- 桥前提 B1（核心）：$k_0=k_r+k_{nr}$，即左端本征衰变率是未猝灭的
      **总**衰变率（实测寿命的倒数），不是辐射速率。
      Bridge premise B1 (core): $k_0=k_r+k_{nr}$, i.e. the left intrinsic
      decay rate is the total *unquenched* decay rate (the reciprocal of the
      observed lifetime), not the radiative rate. -/
  k0_eq : k0 = kr + knr

/-- 规范桥（中文）：给定 $k_r>0$、$k_{nr}\ge0$、$k_q\ge0$、$q\ge0$，
`canonicalBridge` 以 $k_0=k_r+k_{nr}$ 构造一个满足全部桥字段的
`QuenchingBridge`。它证明桥在可容许参数上非空。
    Canonical bridge: for $k_r>0$, $k_{nr}\ge0$, $k_q\ge0$, $q\ge0$,
    `canonicalBridge` builds a `QuenchingBridge` with $k_0=k_r+k_{nr}$,
    satisfying every bridge field.  It proves that the bridge is nonempty on
    admissible parameters. -/
def canonicalBridge (kr knr kq q : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr)
    (hkq : 0 ≤ kq) (hq : 0 ≤ q) : QuenchingBridge where
  kr := kr
  knr := knr
  kq := kq
  q := q
  k0 := kr + knr
  kr_pos := hkr
  knr_nonneg := hknr
  kq_nonneg := hkq
  q_nonneg := hq
  k0_eq := rfl

/-- 谱带桥（中文）：右端辐射速率**由 Strickler–Berg 谱带公式本身给出**，
$k_r=$ `SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g)`，
其正性由右端主结果 `SB.bandRate_pos` 提供。这证明桥可以由右端理论
自身的谱带定理填充，而不只是把 $k_r$ 当作自由参数。
    Band bridge: the right radiative rate is **supplied by the
    Strickler–Berg band formula itself**,
    $k_r=$ `SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g)`,
    whose positivity is provided by the right card's theorem
    `SB.bandRate_pos`.  This shows that the bridge can be inhabited from the
    right theory's own band result, not merely by treating $k_r$ as a free
    parameter. -/
def bandBridge {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    (g kappa n gl gu knr kq q : ℝ) (hg : 0 < g) (hκ : 0 < kappa) (hn : 0 < n)
    (hgl : 0 < gl) (hgu : 0 < gu) (hknr : 0 ≤ knr) (hkq : 0 ≤ kq)
    (hq : 0 ≤ q) : QuenchingBridge where
  kr := SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g)
  knr := knr
  kq := kq
  q := q
  k0 := SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) + knr
  kr_pos := SB.bandRate_pos hN hnu (fun _ => hg) hκ hn hgl hgu
  knr_nonneg := hknr
  kq_nonneg := hkq
  q_nonneg := hq
  k0_eq := rfl

end

end ChemRelation
