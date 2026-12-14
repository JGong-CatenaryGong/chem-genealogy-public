/-
  Relation artifact — proofs for the pair

      left  TH-000028  Förster Resonance Energy Transfer (FRET)          [Forster]
      right TH-000087  Franck–Condon factors / Huang–Rhys Poisson law   [FCPOIS]

  What is proved here, and nothing more:

  * **Interface alignment.**  The left card's card-level law
    `Forster.transferEfficiency` and the tagged model `Forster.modelEfficiency`
    are exactly the scalar profile `forsterProfile` evaluated at `q = R/R₀`;
    the right card's bundled model intensity `FCPOIS.DisplacedEqualFrequencyModel.intensity`
    at `v = 0` is exactly the scalar profile `fcProfile` evaluated at `S = M.S`.
  * **The bridge identity.**  `fcProfile (bridgeS q) = forsterProfile q` with
    `bridgeS q = log (1+q^6)`; it holds for *every* real `q`, hence in particular
    on the physical domain `q ≥ 0`.
  * **The right side's Poisson law survives the bridge.**  At `S = bridgeS q`
    the right card's normalization, mean and generating function still hold, so
    the bridged object is a genuine probability law on `ℕ`, not a formal symbol.
  * **The bridge is forced.**  Any reparameterization reproducing the Förster
    profile from the Franz–Condon profile must equal `bridgeS` on `q ≥ 0`; in
    particular the bridge is not an extra assumption but a consequence of the
    two closed forms.
  * **Distinguishability.**  The natural identification `S = q` fails
    (`e^{-1} ≠ 1/2`), the two profiles even cross between `q = 1` and `q = 2`
    (`1/2 > e^{-1}` but `1/65 < e^{-2}`), and no *affine* reparameterization
    reproduces the Förster profile.  So the relation is a genuinely nonlinear
    reparameterization, not an identity of the two theories.

  No physics is added: no spectral overlap integral, no dipole–dipole coupling,
  no emission spectrum and no Franck–Condon overlap integral is introduced.

  关系工件 —— 证明。这里只证明以下内容，不多不少：

  * **接口对齐**：左卡 `Forster.transferEfficiency` / `Forster.modelEfficiency`
    恰为标量剖面 `forsterProfile` 在 `q=R/R₀` 处的取值；右卡打包模型
    `FCPOIS.DisplacedEqualFrequencyModel.intensity` 在 `v=0` 处恰为标量剖面
    `fcProfile` 在 `S=M.S` 处的取值。
  * **桥恒等式**：`fcProfile (bridgeS q) = forsterProfile q`，其中
    `bridgeS q = log(1+q^6)`；它对**所有**实数 `q` 成立，因此在物理定义域
    `q ≥ 0` 上自然成立。
  * **右侧 Poisson 律经桥保持**：在 `S = bridgeS q` 处右卡的归一化、均值与
    生成函数仍成立，故被桥接的对象是 `ℕ` 上真正的概率律，不是形式符号。
  * **桥是被迫的**：任何能从 FC 剖面重现 Förster 剖面的重参数化都必须在
    `q ≥ 0` 上等于 `bridgeS`；桥不是额外假设，而是两个闭式的推论。
  * **可区分性**：自然识别 `S = q` 不成立（`e^{-1} ≠ 1/2`），两个剖面在
    `q=1` 与 `q=2` 之间甚至交叉（`1/2 > e^{-1}` 但 `1/65 < e^{-2}`），且不存在
    任何**仿射**重参数化能重现 Förster 剖面。因此本关系是真正的非线性
    重参数化，而不是两理论的同一。

  不添加任何物理：不引入光谱重叠积分、偶极—偶极耦合、发射谱或 Franck–Condon
  重叠积分。
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section

namespace ChemRelation

open scoped BigOperators
open ChemLean.Kernel

/-! ### Interface alignment with the two accepted formalizations -/

/-- The left card's card-level efficiency is the scalar profile evaluated at the
dimensionless ratio `q = R/R₀`.

左卡卡片层面的效率就是标量剖面在无量纲比值 `q=R/R₀` 处的取值。 -/
theorem transferEfficiency_eq_forsterProfile (R R0 : ℝ) :
    Forster.transferEfficiency R R0 = forsterProfile (forsterRatio R R0) := rfl

/-- The left card's tagged model efficiency projects onto the scalar profile.

左卡带量纲的模型效率投影为标量剖面。 -/
theorem modelEfficiency_eq_forsterProfile (m : Forster.ForsterModel)
    (R : Quantity Dimension.length) :
    (Forster.modelEfficiency m R).val = forsterProfile (R.val / m.R0.val) := rfl

/-- The right card's bundled model intensity at `v = 0` is the scalar profile at
`S = M.S`.

右卡打包模型在 `v=0` 处的强度就是 `S=M.S` 处的标量剖面。 -/
theorem modelIntensity_zero_eq_fcProfile (M : FCPOIS.DisplacedEqualFrequencyModel) :
    M.intensity 0 = fcProfile M.S := rfl

/-! ### The left scalar profile -/

/-- `forsterProfile` is the left card's closed form `1/(1+q^6)`.

`forsterProfile` 即左卡闭式 `1/(1+q^6)`。 -/
theorem forsterProfile_eq (q : ℝ) : forsterProfile q = 1 / (1 + q ^ 6) := rfl

/-- The Förster profile is strictly positive.

Förster 剖面严格为正。 -/
theorem forsterProfile_pos (q : ℝ) : 0 < forsterProfile q :=
  Forster.ratioEfficiency_pos q

/-- The Förster profile is at most one.

Förster 剖面不超过 1。 -/
theorem forsterProfile_le_one (q : ℝ) : forsterProfile q ≤ 1 :=
  Forster.ratioEfficiency_le_one q

/-- The Förster profile at zero ratio: perfect transfer.

零比值处的 Förster 剖面：完全转移。 -/
theorem forsterProfile_at_zero : forsterProfile 0 = 1 := by
  norm_num [forsterProfile, Forster.ratioEfficiency]

/-- The Förster profile at `q = 1` is exactly `1/2` — the left card's 50 %
transfer point `R = R₀`.

`q = 1` 处的 Förster 剖面恰为 `1/2`，即左卡的 50% 转移点 `R=R₀`。 -/
theorem forsterProfile_at_one : forsterProfile 1 = 1 / 2 :=
  Forster.ratioEfficiency_at_one

/-- The Förster profile at `q = 2` is `1/65`.

`q = 2` 处的 Förster 剖面为 `1/65`。 -/
theorem forsterProfile_at_two : forsterProfile 2 = 1 / 65 := by
  norm_num [forsterProfile, Forster.ratioEfficiency]

/-- On the physical domain the left profile is strictly antitone in the ratio.

在物理定义域上，左侧剖面关于比值严格反单调。 -/
theorem forsterProfile_strictAnti {q₁ q₂ : ℝ} (h₁ : 0 ≤ q₁) (h : q₁ < q₂) :
    forsterProfile q₂ < forsterProfile q₁ :=
  Forster.ratioEfficiency_strictAnti h₁ h

/-! ### The right scalar profile -/

/-- The Franck–Condon weight at `v = 0` is `e^{-S}`.

`v=0` 处的 Franck–Condon 权重为 `e^{-S}`。 -/
theorem fcProfile_eq (S : ℝ) : fcProfile S = Real.exp (-S) := by
  simp [fcProfile, FCPOIS.fcIntensity]

/-- The `v = 0` Franck–Condon weight is strictly positive.

`v=0` 处的 Franck–Condon 权重严格为正。 -/
theorem fcProfile_pos (S : ℝ) : 0 < fcProfile S := by
  rw [fcProfile_eq]
  exact Real.exp_pos _

/-- The `v = 0` Franck–Condon weight is strictly antitone in `S`.

`v=0` 处的 Franck–Condon 权重关于 `S` 严格反单调。 -/
theorem fcProfile_strictAnti {S₁ S₂ : ℝ} (h : S₁ < S₂) :
    fcProfile S₂ < fcProfile S₁ := by
  rw [fcProfile_eq, fcProfile_eq]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- For nonnegative `S` the `v = 0` Franck–Condon weight is at most one, as
required of a probability weight (right card, assumption A3).

当 `S ≥ 0` 时 `v=0` 处的 Franck–Condon 权重不超过 1，符合概率权重的要求
（右卡假设 A3）。 -/
theorem fcProfile_le_one {S : ℝ} (hS : 0 ≤ S) : fcProfile S ≤ 1 := by
  rw [fcProfile_eq, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

/-! ### The bridge map -/

/-- `bridgeS 0 = 0`: zero Förster ratio corresponds to zero Huang–Rhys factor.

`bridgeS 0 = 0`：零 Förster 比值对应零 Huang–Rhys 因子。 -/
theorem bridgeS_zero : bridgeS 0 = 0 := by
  norm_num [bridgeS]

/-- `bridgeS 1 = log 2`, so the 50 % Förster point sits at `S = log 2`.

`bridgeS 1 = log 2`：Förster 的 50% 点位于 `S = log 2`。 -/
theorem bridgeS_one : bridgeS 1 = Real.log 2 := by
  norm_num [bridgeS]

/-- `bridgeS 2 = log 65`.

`bridgeS 2 = log 65`。 -/
theorem bridgeS_two : bridgeS 2 = Real.log 65 := by
  norm_num [bridgeS]

/-- The bridge lands in the right card's probabilistic domain: `0 ≤ bridgeS q`
for every real `q`.

桥落在右卡的概率定义域内：对每个实数 `q` 都有 `0 ≤ bridgeS q`。 -/
theorem bridgeS_nonneg (q : ℝ) : 0 ≤ bridgeS q := by
  rw [bridgeS]
  apply Real.log_nonneg
  have h : 0 ≤ q ^ 6 := by positivity
  linarith

/-- The bridge is strictly increasing on the physical domain.

桥在物理定义域上严格递增。 -/
theorem bridgeS_strictMono {q₁ q₂ : ℝ} (h₁ : 0 ≤ q₁) (h : q₁ < q₂) :
    bridgeS q₁ < bridgeS q₂ := by
  rw [bridgeS, bridgeS]
  have hpow : q₁ ^ 6 < q₂ ^ 6 := pow_lt_pow_left₀ h h₁ (by norm_num)
  apply Real.log_lt_log
  · have : 0 ≤ q₁ ^ 6 := by positivity
    linarith
  · linarith

/-- The bridge is admissible: it keeps the right card's Huang–Rhys factor
nonnegative.

桥是可容许的：它保持右卡 Huang–Rhys 因子非负。 -/
theorem bridgeS_admissible : Admissible bridgeS := fun q _ => bridgeS_nonneg q

/-! ### The bridge identity and its consequences -/

/-- **The bridge identity, unrestricted form.**  For every real `q`,
`fcProfile (bridgeS q) = forsterProfile q`, i.e.
`e^{-log(1+q^6)} = 1/(1+q^6)`.

**桥恒等式（无限制形式）**：对每个实数 `q` 有
`fcProfile (bridgeS q) = forsterProfile q`，即 `e^{-log(1+q^6)} = 1/(1+q^6)`。 -/
theorem bridgeS_identity_all (q : ℝ) : fcProfile (bridgeS q) = forsterProfile q := by
  rw [fcProfile_eq, forsterProfile_eq, one_div, bridgeS, Real.exp_neg,
    Real.exp_log (by positivity : (0 : ℝ) < 1 + q ^ 6)]

/-- **The bridge identity on the physical domain**: `bridgeS` is a bridge for the
two accepted formalizations.

**物理定义域上的桥恒等式**：`bridgeS` 是两套已接受形式化的桥。 -/
theorem bridgeS_identity : BridgeIdentity bridgeS := fun q _ => bridgeS_identity_all q

/-- Any bridge must equal `bridgeS` on the physical domain: the reparameterization
is forced by the two closed forms.

任何桥都必须在物理定义域上等于 `bridgeS`：重参数化被两个闭式唯一确定。 -/
theorem bridge_forced (Φ : ℝ → ℝ) (hΦ : BridgeIdentity Φ) :
    ∀ q : ℝ, 0 ≤ q → Φ q = bridgeS q := by
  intro q hq
  have h := hΦ q hq
  rw [fcProfile_eq, forsterProfile_eq, one_div] at h
  have hx : 0 < 1 + q ^ 6 := by positivity
  have hlog : Real.log (Real.exp (-(Φ q))) = Real.log ((1 + q ^ 6)⁻¹) := by rw [h]
  rw [Real.log_exp, Real.log_inv] at hlog
  have hq6 : Real.log (1 + q ^ 6) = bridgeS q := rfl
  linarith

/-- The bridge is characterized exactly: a reparameterization is a bridge iff it
equals `bridgeS` on the physical domain.  (Forward direction: `bridge_forced`;
backward direction: `bridgeS_identity`.)

桥被精确刻画：重参数化是桥当且仅当它在物理定义域上等于 `bridgeS`。
（正向：`bridge_forced`；反向：`bridgeS_identity`。） -/
theorem bridge_iff (Φ : ℝ → ℝ) :
    BridgeIdentity Φ ↔ ∀ q : ℝ, 0 ≤ q → Φ q = bridgeS q := by
  constructor
  · exact bridge_forced Φ
  · intro h q hq
    rw [h q hq]
    exact bridgeS_identity q hq

/-- The bridge demanded by the correspondence is strictly smaller than the
sixth power of the reduced distance: `log (1+q^6) < q^6` for `q > 0`.

对应关系要求的桥严格小于约化距离的六次幂：`q>0` 时 `log(1+q^6) < q^6`。 -/
theorem bridgeS_lt_sixth_power {q : ℝ} (hq : 0 < q) : bridgeS q < q ^ 6 := by
  have h6 : 0 < q ^ 6 := by positivity
  have hx : 0 < 1 + q ^ 6 := by linarith
  have hx1 : 1 + q ^ 6 ≠ 1 := by linarith
  have h := Real.log_lt_sub_one_of_pos hx hx1
  rw [bridgeS]
  linarith

/-- For `q ≥ 1` the bridge grows only logarithmically in `q`:
`bridgeS q ≤ log 2 + 6 log q`.  So the parameter map is strongly sub-polynomial
at large `q`, unlike the `q^6` Förster rate law.

当 `q ≥ 1` 时桥关于 `q` 仅对数增长：`bridgeS q ≤ log 2 + 6 log q`。因此该参数
映射在大 `q` 处远弱于多项式，与 Förster 的 `q^6` 速率律形成对比。 -/
theorem bridgeS_log_growth {q : ℝ} (hq : 1 ≤ q) :
    bridgeS q ≤ Real.log 2 + 6 * Real.log q := by
  have h6 : 1 ≤ q ^ 6 := one_le_pow₀ hq
  have hle : 1 + q ^ 6 ≤ 2 * q ^ 6 := by linarith
  have hx : 0 < 1 + q ^ 6 := by linarith
  have h := Real.log_le_log hx hle
  rw [bridgeS]
  calc Real.log (1 + q ^ 6) ≤ Real.log (2 * q ^ 6) := h
    _ = Real.log 2 + 6 * Real.log q := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : q ^ 6 ≠ 0),
          Real.log_pow]
        push_cast
        ring

/-- Every bridge is automatically admissible: the identity itself forces
`Φ q ≥ 0`, so admissibility is derived, not assumed.

每个桥自动可容许：恒等式本身迫使 `Φ q ≥ 0`，故可容许性是推出的而非假设的。 -/
theorem bridgeIdentity_admissible (Φ : ℝ → ℝ) (hΦ : BridgeIdentity Φ) : Admissible Φ := by
  intro q hq
  rw [bridge_forced Φ hΦ q hq]
  exact bridgeS_nonneg q

/-- At the bridged parameter the right card's generating function returns the
left card's efficiency at `z = 0`.

在桥参数处，右卡生成函数在 `z=0` 处返回左卡效率。 -/
theorem generating_at_zero (q : ℝ) :
    (∑' v : ℕ, FCPOIS.fcIntensity (bridgeS q) v * (0 : ℝ) ^ v) = forsterProfile q := by
  rw [FCPOIS.fcIntensity_generating]
  have harg : bridgeS q * (0 - 1) = -bridgeS q := by ring
  rw [harg, ← fcProfile_eq]
  exact bridgeS_identity_all q

/-- If the right card's bundled displaced equal-frequency model carries the
bridged Huang–Rhys factor, its `v = 0` intensity equals the left card's
efficiency.

若右卡打包的等频纯位移模型携带桥接的 Huang–Rhys 因子，则其 `v=0` 强度等于
左卡的效率。 -/
theorem bridge_on_model (M : FCPOIS.DisplacedEqualFrequencyModel) {q : ℝ}
    (hS : M.S = bridgeS q) : M.intensity 0 = forsterProfile q := by
  rw [modelIntensity_zero_eq_fcProfile, hS]
  exact bridgeS_identity_all q

/-- The bridged value of the right card's mean identity.

右卡均值恒等式在桥接处的取值。 -/
theorem bridge_mean (q : ℝ) :
    (∑' v : ℕ, (v : ℝ) * FCPOIS.fcIntensity (bridgeS q) v) = bridgeS q :=
  FCPOIS.fcIntensity_tsum_mean (bridgeS q)

/-- The bridged value of the right card's variance identity.

右卡方差恒等式在桥接处的取值。 -/
theorem bridge_variance (q : ℝ) :
    (∑' v : ℕ, ((v : ℝ) - bridgeS q) ^ 2 * FCPOIS.fcIntensity (bridgeS q) v) = bridgeS q :=
  FCPOIS.fcIntensity_tsum_variance (bridgeS q)

/-- The bridged value of the right card's normalization.

右卡归一化在桥接处的取值。 -/
theorem bridge_normalization (q : ℝ) :
    (∑' v : ℕ, FCPOIS.fcIntensity (bridgeS q) v) = 1 :=
  FCPOIS.fcIntensity_tsum_sum (bridgeS q)

/-! ### Distinguishability: the bridge is nonlinear -/

/-- Under the natural identification `S = q` the two profiles already differ at
`q = 1`: `e^{-1} < 1/2`.

在自然识别 `S = q` 下，两个剖面在 `q=1` 处即不同：`e^{-1} < 1/2`。 -/
theorem fcProfile_one_lt_forsterProfile_one : fcProfile 1 < forsterProfile 1 := by
  rw [forsterProfile_at_one, fcProfile_eq, Real.exp_neg]
  have h : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 Real.exp_one_gt_two
  simpa using h

/-- The two profiles cross between `q = 1` and `q = 2`: at `q = 2` the Förster
value `1/65` is *below* `e^{-2}`.

两个剖面在 `q=1` 与 `q=2` 之间交叉：在 `q=2` 处 Förster 值 `1/65` **低于** `e^{-2}`。 -/
theorem forsterProfile_two_lt_fcProfile_two : forsterProfile 2 < fcProfile 2 := by
  rw [forsterProfile_at_two, fcProfile_eq, Real.exp_neg]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h9 : Real.exp 2 < 9 := by
    rw [h2]
    have hlt : Real.exp 1 * Real.exp 1 < 3 * 3 :=
      mul_lt_mul Real.exp_one_lt_three (le_of_lt Real.exp_one_lt_three)
        (Real.exp_pos 1) (by norm_num : (0 : ℝ) ≤ 3)
    norm_num at hlt ⊢
    linarith
  have h : (65 : ℝ)⁻¹ < (Real.exp 2)⁻¹ :=
    (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 65) (Real.exp_pos 2)).2 (by linarith)
  simpa using h

/-- The bridge is not the identity reparameterization.

桥不是恒等重参数化。 -/
theorem bridgeS_one_lt_one : bridgeS 1 < 1 := by
  rw [bridgeS_one]
  have h : Real.exp (Real.log 2) < Real.exp 1 := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_one_gt_two
  exact Real.exp_lt_exp.mp h

/-- The bridge is not the identity reparameterization (explicit inequality form).

桥不是恒等重参数化（显式不等式形式）。 -/
theorem bridgeS_one_ne_one : bridgeS 1 ≠ 1 := ne_of_lt bridgeS_one_lt_one

/-- **No affine reparameterization works.**  There are no `a, b : ℝ` with
`fcProfile (a·q + b) = forsterProfile q` for all `q ≥ 0`; the bridge is
necessarily nonlinear.

**不存在仿射重参数化。** 不存在 `a, b : ℝ` 使
`fcProfile (a·q + b) = forsterProfile q` 对所有 `q ≥ 0` 成立；桥必然非线性。 -/
theorem no_affine_bridge :
    ¬ ∃ a b : ℝ, ∀ q : ℝ, 0 ≤ q → fcProfile (a * q + b) = forsterProfile q := by
  rintro ⟨a, b, h⟩
  have h0 : a * 0 + b = bridgeS 0 := bridge_forced _ h 0 (le_refl 0)
  have h1 : a * 1 + b = bridgeS 1 := bridge_forced _ h 1 (by norm_num)
  have h2 : a * 2 + b = bridgeS 2 := bridge_forced _ h 2 (by norm_num)
  rw [bridgeS_zero] at h0
  rw [bridgeS_one] at h1
  rw [bridgeS_two] at h2
  have hb : b = 0 := by simpa using h0
  have ha : a = Real.log 2 := by rw [hb] at h1; simpa using h1
  have hlog : Real.log 65 = Real.log 4 := by
    have h2' : a * 2 + b = Real.log 65 := h2
    rw [ha, hb] at h2'
    have h4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have h65 : (65 : ℝ) = 4 :=
    Real.log_injOn_pos (by norm_num : (65 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0) hlog
  norm_num at h65

/-- The two scalar profiles are both strictly antitone on their physical
domains, which is exactly the shape class the bridge matches.

两个标量剖面在各自物理定义域上都严格反单调，这正是桥所匹配的形状类。 -/
theorem profiles_strictAnti :
    (∀ q₁ q₂ : ℝ, 0 ≤ q₁ → q₁ < q₂ → forsterProfile q₂ < forsterProfile q₁) ∧
    (∀ S₁ S₂ : ℝ, S₁ < S₂ → fcProfile S₂ < fcProfile S₁) :=
  ⟨fun _ _ h₁ h => forsterProfile_strictAnti h₁ h, fun _ _ h => fcProfile_strictAnti h⟩

end ChemRelation
