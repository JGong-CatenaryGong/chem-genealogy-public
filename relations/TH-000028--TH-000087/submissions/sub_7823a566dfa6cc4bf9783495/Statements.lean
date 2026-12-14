/-
  Relation artifact — public statements for the pair

      left  TH-000028  Förster Resonance Energy Transfer (FRET)          [Forster]
      right TH-000087  Franck–Condon factors / Huang–Rhys Poisson law   [FCPOIS]

  The primary theorem `ChemRelation.Result` collects the strictly provable
  relation inside the declared candidate space (single-scalar profiles, explicit
  bridge `S = log (1+q^6)`):

  * the exact bridge identity between the left card's Förster efficiency and the
    right card's `v = 0` Franck–Condon weight;
  * the right card's Poisson normalization and mean identities at the bridged
    parameter;
  * the same identity instantiated on the right card's bundled displaced
    equal-frequency model;
  * uniqueness (the bridge is forced by the two closed forms);
  * non-existence of any affine reparameterization;
  * distinguishability of the two profiles (they differ at `q = 1` and cross
    between `q = 1` and `q = 2`) and the fact that the bridge is not the identity;
  * a concrete, non-vacuous witness at `q = 1` and `q = 2`.

  Boundary/exclusion lemmas record where the correspondence degenerates: at
  `q = 0` both profiles are `1` and the bridge is trivial; the bridge is even
  (`bridgeS (-q) = bridgeS q`), so it is not injective on `ℝ` and the physical
  domain `q ≥ 0` is essential (this is exactly the role of the left card's
  domain assumption A2 and of `Forster.witness_negative_distance`).

  关系工件 —— 公开陈述。

  主定理 `ChemRelation.Result` 汇总候选空间（单标量剖面、显式桥
  `S = log(1+q^6)`）内严格可证的关系：左侧 Förster 效率与右侧 `v=0`
  Franck–Condon 权重的精确桥恒等式；右卡 Poisson 归一化与均值恒等式在桥接参数
  处的取值；同一恒等式在右卡打包等频纯位移模型上的实例化；桥的唯一性（被两个
  闭式迫使）；不存在任何仿射重参数化；两个剖面的可区分性（在 `q=1` 处不同，
  且在 `q=1` 与 `q=2` 之间交叉）以及桥不是恒等映射；`q=1`、`q=2` 处的具体
  非空见证。

  边界/排除引理记录对应关系的退化点：`q=0` 处两个剖面都为 `1`，桥平凡；
  桥是偶函数（`bridgeS (-q) = bridgeS q`），故在 `ℝ` 上非单射，物理定义域
  `q ≥ 0` 是本质的（这正是左卡定义域假设 A2 与
  `Forster.witness_negative_distance` 的作用）。
-/
import Proofs

noncomputable section

namespace ChemRelation

open scoped BigOperators

/-- **Primary relation result.**

Inside the declared candidate space (the two formalizations' single-scalar
profiles, compared through the explicit bridge `bridgeS q = log (1+q^6)`), the
following hold:

1. `BridgeIdentity bridgeS` — the left card's Förster efficiency profile
   `Forster.ratioEfficiency q = 1/(1+q^6)` is *exactly* the right card's
   Franck–Condon `v = 0` weight `FCPOIS.fcIntensity S 0 = e^{-S}` at
   `S = log (1+q^6)`.
2. At the bridged parameter the right card's Poisson law is still normalized:
   `∑_v P_v = 1` (`FCPOIS.fcIntensity_tsum_sum`).
3. At the bridged parameter its mean equals the bridge parameter:
   `∑_v v P_v = S = log (1+q^6)` (`FCPOIS.fcIntensity_tsum_mean`).
4. The identity holds on the right card's bundled displaced equal-frequency
   model: if `M.S = bridgeS q`, then `M.intensity 0 = forsterProfile q`.
5. The bridge is *forced*: any reparameterization reproducing the Förster
   profile from the Franck–Condon profile agrees with `bridgeS` on `q ≥ 0`.
6. No affine reparameterization works.
7. The two profiles are distinguishable: at `q = 1`, `e^{-1} < 1/2`; at
   `q = 2`, `1/65 < e^{-2}` (so they cross between 1 and 2).
8. The bridge is not the identity reparameterization (`bridgeS 1 = log 2 ≠ 1`).
9. Concrete witness at `q = 1`: `forsterProfile 1 = 1/2`,
   `fcProfile (bridgeS 1) = 1/2`, `bridgeS 1 = log 2`.

**主关系结果。** 在声明的候选空间内（双方形式化的单标量剖面，通过显式桥
`bridgeS q = log(1+q^6)` 比较），以下成立：

1. `BridgeIdentity bridgeS` —— 左卡 Förster 效率剖面
   `Forster.ratioEfficiency q = 1/(1+q^6)` **恰等于**右卡在
   `S = log(1+q^6)` 处的 Franck–Condon `v=0` 权重
   `FCPOIS.fcIntensity S 0 = e^{-S}`；
2. 在桥接参数处右卡 Poisson 律仍归一：`∑_v P_v = 1`
   （`FCPOIS.fcIntensity_tsum_sum`）；
3. 在桥接参数处其均值等于桥参数：`∑_v v P_v = S = log(1+q^6)`
   （`FCPOIS.fcIntensity_tsum_mean`）；
4. 该恒等式在右卡打包的等频纯位移模型上成立：若 `M.S = bridgeS q`，则
   `M.intensity 0 = forsterProfile q`；
5. 桥是**被迫的**：任何能用 FC 剖面重现 Förster 剖面的重参数化都在 `q ≥ 0`
   上与 `bridgeS` 一致；
6. 不存在仿射重参数化；
7. 两个剖面可区分：`q=1` 处 `e^{-1} < 1/2`；`q=2` 处 `1/65 < e^{-2}`
   （故在 1 与 2 之间交叉）；
8. 桥不是恒等重参数化（`bridgeS 1 = log 2 ≠ 1`）；
9. `q=1` 处的具体见证：`forsterProfile 1 = 1/2`、
   `fcProfile (bridgeS 1) = 1/2`、`bridgeS 1 = log 2`。 -/
theorem Result :
    BridgeIdentity bridgeS ∧
    (∀ q : ℝ, (∑' v : ℕ, FCPOIS.fcIntensity (bridgeS q) v) = 1) ∧
    (∀ q : ℝ, (∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity (bridgeS q) v) = bridgeS q) ∧
    (∀ (M : FCPOIS.DisplacedEqualFrequencyModel) (q : ℝ), M.S = bridgeS q →
      M.intensity 0 = forsterProfile q) ∧
    (∀ Φ : ℝ → ℝ, BridgeIdentity Φ → ∀ q : ℝ, 0 ≤ q → Φ q = bridgeS q) ∧
    (¬ ∃ a b : ℝ, ∀ q : ℝ, 0 ≤ q → fcProfile (a * q + b) = forsterProfile q) ∧
    (fcProfile 1 < forsterProfile 1 ∧ forsterProfile 2 < fcProfile 2) ∧
    (bridgeS 1 ≠ 1) ∧
    (forsterProfile 1 = 1 / 2 ∧ fcProfile (bridgeS 1) = 1 / 2 ∧
      bridgeS 1 = Real.log 2) :=
  ⟨bridgeS_identity,
   bridge_normalization,
   bridge_mean,
   fun M q hS => bridge_on_model M hS,
   bridge_forced,
   no_affine_bridge,
   ⟨fcProfile_one_lt_forsterProfile_one, forsterProfile_two_lt_fcProfile_two⟩,
   bridgeS_one_ne_one,
   ⟨forsterProfile_at_one, by rw [bridgeS_identity_all]; exact forsterProfile_at_one,
     bridgeS_one⟩⟩

/-- **Concrete non-vacuity witness at `q = 1`.**  The bridge maps the left
card's 50 % point `q = 1` to the right card's Huang–Rhys factor `log 2`, and the
right card's Poisson weight there is exactly `1/2`.

**`q=1` 处的具体非空见证。** 桥把左卡的 50% 点 `q=1` 送到右卡的 Huang–Rhys
因子 `log 2`，而右卡在该处的 Poisson 权重恰为 `1/2`。 -/
theorem witness_unit_ratio :
    forsterProfile 1 = 1 / 2 ∧ fcProfile (bridgeS 1) = 1 / 2 ∧
      bridgeS 1 = Real.log 2 ∧ 0 < bridgeS 1 := by
  refine ⟨forsterProfile_at_one, ?_, bridgeS_one, ?_⟩
  · rw [bridgeS_identity_all]
    exact forsterProfile_at_one
  · rw [bridgeS_one]
    exact Real.log_pos (by norm_num)

/-- **Concrete non-vacuity witness at `q = 2`.**  The bridge sends `q = 2` to
`log 65`, and both sides take the value `1/65` there.

**`q=2` 处的具体非空见证。** 桥把 `q=2` 送到 `log 65`，两侧在该处的取值都是
`1/65`。 -/
theorem witness_double_ratio :
    forsterProfile 2 = 1 / 65 ∧ fcProfile (bridgeS 2) = 1 / 65 ∧
      bridgeS 2 = Real.log 65 := by
  refine ⟨forsterProfile_at_two, ?_, bridgeS_two⟩
  rw [bridgeS_identity_all]
  exact forsterProfile_at_two

/-! ### Boundary and exclusion points -/

/-- **Boundary `q = 0`.**  At zero Förster ratio the bridge is trivial: `S = 0`
and both profiles equal one.  The coincidence therefore carries no information
at the origin.

**边界 `q = 0`。** 在零 Förster 比值处桥是平凡的：`S = 0`，两个剖面都等于 1；
因此该巧合在原点处不携带信息。 -/
theorem boundary_zero :
    bridgeS 0 = 0 ∧ forsterProfile 0 = 1 ∧ fcProfile 0 = 1 := by
  refine ⟨bridgeS_zero, forsterProfile_at_zero, ?_⟩
  rw [fcProfile_eq, neg_zero, Real.exp_zero]

/-- **Exclusion point: negative ratios.**  The bridge is even,
`bridgeS (-q) = bridgeS q`, because the Förster law depends on `q` only through
`q^6`.  Hence `bridgeS` is *not* injective on `ℝ`: the physical domain `q ≥ 0`
is essential, exactly as the left card's assumption A2 states.

**排除点：负比值。** 桥是偶函数 `bridgeS (-q) = bridgeS q`，因为 Förster 律只通过
`q^6` 依赖 `q`。因此 `bridgeS` 在 `ℝ` 上**不是**单射：物理定义域 `q ≥ 0` 是本质
的，这正是左卡假设 A2 所述。 -/
theorem bridgeS_neg (q : ℝ) : bridgeS (-q) = bridgeS q := by
  rw [bridgeS, bridgeS]
  have h : (-q) ^ 6 = q ^ 6 := by ring
  rw [h]

/-- The bridge is not injective on the unrestricted real line.

桥在无限制实轴上不是单射。 -/
theorem bridgeS_not_injective : ¬ Function.Injective bridgeS := by
  intro hinj
  have h : bridgeS (-1) = bridgeS 1 := bridgeS_neg 1
  have h' : (-1 : ℝ) = 1 := hinj h
  norm_num at h'

/-- The left card's own negative-distance witness transfers through the bridge:
`q = -1` also gives efficiency `1/2` and the same Huang–Rhys factor `log 2`.

左卡自身的负距离见证经桥转写：`q = -1` 同样给出效率 `1/2` 与相同的
Huang–Rhys 因子 `log 2`。 -/
theorem boundary_negative_ratio :
    forsterProfile (-1) = 1 / 2 ∧ fcProfile (bridgeS (-1)) = 1 / 2 := by
  have hneg : forsterProfile (-1) = 1 / 2 := by
    norm_num [forsterProfile, Forster.ratioEfficiency]
  refine ⟨hneg, ?_⟩
  rw [bridgeS_neg, bridgeS_identity_all]
  exact forsterProfile_at_one

/-- **Exclusion point: the natural identification `S = q`.**  With `S = q` the
two profiles already differ at `q = 1`, so the two closed forms are not the same
function of the same parameter.

**排除点：自然识别 `S = q`。** 在 `S = q` 下两个剖面在 `q = 1` 处即不同，故两个
闭式不是同一参数下的同一函数。 -/
theorem exclusion_natural_identification : fcProfile 1 ≠ forsterProfile 1 :=
  ne_of_lt fcProfile_one_lt_forsterProfile_one

end ChemRelation
