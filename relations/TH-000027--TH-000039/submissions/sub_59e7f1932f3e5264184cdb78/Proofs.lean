/-
  ChemRelation — proofs for the relation between
  TH-000027 (Fluorescence-Phosphorescence, `FluorPhos`) and
  TH-000039 (Stokes Shift, `StokesShift`).

  Structure of the development:

  1. The shared algebraic principle `additive_common_shift`,
     `multiplicative_common_scale` and `log_common_scale`: a common
     one-parameter perturbation cancels from a ratio (multiplicative case) or
     from a difference (additive case), and the multiplicative case is the
     additive case transported along `Real.log`.
  2. The left instance: changing `kIC` rescales `Φ_F` and `Φ_P` by the *same*
     positive factor, so the yield ratio is invariant.  The companion yields
     themselves vary (`left_yield_variation`).
  3. The right instance: changing `e00` shifts `E_abs` and `E_em` by the *same*
     additive constant, so the Stokes shift is invariant.  The companion
     energies themselves vary (`right_yield_variation`).
  4. The encoding bridge: `bridgeLam L` is the unique curvature making the right
     shift equal the left ratio; the match is independent of `e00` and of
     admissible `kIC`.
  5. Bridge necessity: no curvature that is a function of only the S₁ data or
     only the T₁ data can reproduce the left ratio; in particular the naive
     S₁-only bridge `λ = k_ISC/(2 k_F)` fails whenever `k_NR > 0`.  Hence the
     correspondence is not definitional and needs the explicit bridge.
  6. The degenerate limits `k_ISC = 0` and `k_P = 0`: the encoding value is `0`,
     the two invariants agree at `λ = 0`, but the right card's `λ > 0` scope is
     violated; this is the precise scope restriction carried by
     `RatioShiftBridge.lam_pos`.

  No forbidden proof construct is used; all theorems are closed proofs.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChemRelation

/-! ### 1. The shared algebraic principle -/

/-- 共享代数原理（加法形式）：两个数同时加上同一个常数，其差不变。
    Shared algebraic principle (additive form): adding the same constant to two
    numbers leaves their difference unchanged. -/
theorem additive_common_shift (u v δ : ℝ) : (u + δ) - (v + δ) = u - v := by
  ring

/-- 共享代数原理（乘法形式）：两个数同时乘以同一个非零常数，其商不变。
    Shared algebraic principle (multiplicative form): multiplying two numbers by
    the same nonzero constant leaves their quotient unchanged. -/
theorem multiplicative_common_scale (x y g : ℝ) (hg : g ≠ 0) :
    (g * x) / (g * y) = x / y := by
  field_simp

/-- 共享代数原理（对数转移）：乘法形式是加法形式沿 `Real.log` 的像。对正数
`x,y,g`，`log (g*x) - log (g*y) = log x - log y` 就是加法形式在
`(log x + log g, log y + log g)` 上的实例。
    Shared algebraic principle (logarithmic transfer): the multiplicative form
    is the additive form transported along `Real.log`.  For positive `x,y,g`,
    `log (g*x) - log (g*y) = log x - log y` is the additive form applied to
    `(log x + log g, log y + log g)`. -/
theorem log_common_scale (x y g : ℝ) (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) :
    Real.log (g * x) - Real.log (g * y) = Real.log x - Real.log y := by
  rw [Real.log_mul (ne_of_gt hg) (ne_of_gt hx),
    Real.log_mul (ne_of_gt hg) (ne_of_gt hy)]
  ring

/-! ### 2. The left instance: multiplicative common factor -/

/-- 左端不变量等于卡片主公式：$\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$。
    The left invariant equals the card's main formula. -/
theorem leftInvariant_eq (L : FluorPhos.LevelScheme) :
    leftInvariant L = (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := by
  unfold leftInvariant
  exact FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield L

/-- 左端不变量是桥值的两倍：`leftInvariant L = 2 * bridgeLam L`。
    The left invariant is twice the bridge value. -/
theorem leftInvariant_eq_two_bridgeLam (L : FluorPhos.LevelScheme) :
    leftInvariant L = 2 * bridgeLam L := by
  rw [leftInvariant_eq]
  unfold bridgeLam
  ring

/-- 改变 `kIC` 后荧光产率的公共缩放律：$\Phi_F' = (K/K')\,\Phi_F$，其中
$K=k_F+k_{ISC}+k_{IC}$、$K'=k_F+k_{ISC}+k_{IC}'$。
    Common scaling law of the fluorescence yield after changing `kIC`:
    $\Phi_F' = (K/K')\,\Phi_F$. -/
theorem withIC_fluorescenceYield_scale (L : FluorPhos.LevelScheme) (kIC' : ℝ)
    (hkIC' : 0 ≤ kIC') (hS1 : 0 < L.kF + L.kISC + kIC') :
    (withIC L kIC' hkIC' hS1).fluorescenceYield =
      (L.s1Total / (withIC L kIC' hkIC' hS1).s1Total) * L.fluorescenceYield := by
  rw [FluorPhos.LevelScheme.fluorescenceYield_eq,
    FluorPhos.LevelScheme.fluorescenceYield_eq]
  simp only [withIC, FluorPhos.LevelScheme.s1Total]
  have hA : (L.kF + L.kISC + L.kIC) ≠ 0 := ne_of_gt L.s1Total_pos
  have hA' : (L.kF + L.kISC + kIC') ≠ 0 := ne_of_gt hS1
  field_simp

/-- 改变 `kIC` 后磷光产率的同一公共缩放律：$\Phi_P' = (K/K')\,\Phi_P$。
    The same common scaling law for the phosphorescence yield. -/
theorem withIC_phosphorescenceYield_scale (L : FluorPhos.LevelScheme) (kIC' : ℝ)
    (hkIC' : 0 ≤ kIC') (hS1 : 0 < L.kF + L.kISC + kIC') :
    (withIC L kIC' hkIC' hS1).phosphorescenceYield =
      (L.s1Total / (withIC L kIC' hkIC' hS1).s1Total) * L.phosphorescenceYield := by
  rw [FluorPhos.LevelScheme.phosphorescenceYield_eq,
    FluorPhos.LevelScheme.phosphorescenceYield_eq]
  simp only [withIC, FluorPhos.LevelScheme.s1Total]
  have hA : (L.kF + L.kISC + L.kIC) ≠ 0 := ne_of_gt L.s1Total_pos
  have hA' : (L.kF + L.kISC + kIC') ≠ 0 := ne_of_gt hS1
  have hT : (L.kP + L.kNR) ≠ 0 := ne_of_gt L.t1Total_pos
  field_simp

/-- 左端卡片的共同乘法扰动（中文）：两个产率按同一正因子缩放，因此比值不变。
这是共享代数原理的乘法实例。
    The left card's common multiplicative perturbation: both yields are scaled
    by the same positive factor, so their ratio is unchanged.  This is the
    multiplicative instance of the shared algebraic principle. -/
theorem withIC_ratio (L : FluorPhos.LevelScheme) (kIC' : ℝ)
    (hkIC' : 0 ≤ kIC') (hS1 : 0 < L.kF + L.kISC + kIC') :
    leftInvariant (withIC L kIC' hkIC' hS1) = leftInvariant L := by
  unfold leftInvariant
  rw [withIC_fluorescenceYield_scale, withIC_phosphorescenceYield_scale]
  have hg : L.s1Total / (withIC L kIC' hkIC' hS1).s1Total ≠ 0 :=
    ne_of_gt (div_pos L.s1Total_pos hS1)
  exact multiplicative_common_scale L.phosphorescenceYield L.fluorescenceYield _ hg

/-- 桥值与 `kIC` 无关：`bridgeLam (withIC L kIC') = bridgeLam L`。
    The bridge value does not depend on `kIC`. -/
theorem bridgeLam_independent_of_ic (L : FluorPhos.LevelScheme) (kIC' : ℝ)
    (hkIC' : 0 ≤ kIC') (hS1 : 0 < L.kF + L.kISC + kIC') :
    bridgeLam (withIC L kIC' hkIC' hS1) = bridgeLam L := by
  unfold bridgeLam
  simp only [withIC]

/-- 左端伴随可观察量的变化：存在两个能级方案，它们的不变量相同，但两个产率都不同。
这是“只有不变量被桥匹配、个体产率不被匹配”的非平凡性见证。
    Variation of the left companion observables: two level schemes with the same
    invariant but different individual yields.  This witnesses that only the
    invariant is matched by the bridge, not the individual yields. -/
theorem left_yield_variation :
    ∃ L₁ L₂ : FluorPhos.LevelScheme,
      leftInvariant L₁ = leftInvariant L₂ ∧
      L₁.fluorescenceYield ≠ L₂.fluorescenceYield ∧
      L₁.phosphorescenceYield ≠ L₂.phosphorescenceYield := by
  refine ⟨schemeS1B, schemeIC1, ?_, ?_, ?_⟩
  · rw [leftInvariant_eq, leftInvariant_eq]
    norm_num [schemeS1B, schemeIC1]
  · rw [FluorPhos.LevelScheme.fluorescenceYield_eq,
      FluorPhos.LevelScheme.fluorescenceYield_eq]
    norm_num [schemeS1B, schemeIC1]
  · rw [FluorPhos.LevelScheme.phosphorescenceYield_eq,
      FluorPhos.LevelScheme.phosphorescenceYield_eq]
    norm_num [schemeS1B, schemeIC1]

/-! ### 3. The right instance: additive common offset -/

/-- 右端不变量等于 $2\lambda$（右端卡片的主恒等式）。
    The right invariant equals $2\lambda$ (the right card's main identity). -/
theorem rightInvariant_eq_two_lam (lam e00 : ℝ) :
    rightInvariant lam e00 = 2 * lam := by
  unfold rightInvariant
  exact StokesShift.stokes_shift_eq_two_lambda lam e00

/-- 右端不变量的 `e00` 独立性（右端卡片的平移不变性）。
    `e00`-independence of the right invariant (the right card's offset
    invariance). -/
theorem rightInvariant_independent_of_e00 (lam e00₁ e00₂ : ℝ) :
    rightInvariant lam e00₁ = rightInvariant lam e00₂ := by
  unfold rightInvariant
  exact StokesShift.stokes_shift_independent_of_e00 lam e00₁ e00₂

/-- 右端卡片的共同加法扰动（中文）：吸收能与发射能同时平移同一个常数
$e_{00}' - e_{00}$，因此它们的差不变。这是共享代数原理的加法实例。
    The right card's common additive perturbation: absorption and emission
    energies are both shifted by the same constant $e_{00}' - e_{00}$, so their
    difference is unchanged.  This is the additive instance of the shared
    algebraic principle. -/
theorem right_common_shift (lam e00₁ e00₂ : ℝ) :
    StokesShift.absorptionEnergy lam e00₂ =
        StokesShift.absorptionEnergy lam e00₁ + (e00₂ - e00₁) ∧
      StokesShift.emissionEnergy lam e00₂ =
        StokesShift.emissionEnergy lam e00₁ + (e00₂ - e00₁) := by
  constructor
  · rw [StokesShift.absorptionEnergy_eq, StokesShift.absorptionEnergy_eq]
    ring
  · rw [StokesShift.emissionEnergy_eq, StokesShift.emissionEnergy_eq]
    ring

/-- 右端伴随可观察量的变化：存在两个 $e_{00}$ 值，使绝对吸收能与绝对发射能都改变，
而 Stokes 位移不变。The right companion observables vary with `e00` while the
Stokes shift is constant. -/
theorem right_yield_variation :
    ∃ e00₁ e00₂ : ℝ,
      StokesShift.absorptionEnergy 1 e00₁ ≠ StokesShift.absorptionEnergy 1 e00₂ ∧
      StokesShift.emissionEnergy 1 e00₁ ≠ StokesShift.emissionEnergy 1 e00₂ ∧
      rightInvariant 1 e00₁ = rightInvariant 1 e00₂ := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · rw [StokesShift.absorptionEnergy_eq, StokesShift.absorptionEnergy_eq]
    norm_num
  · rw [StokesShift.emissionEnergy_eq, StokesShift.emissionEnergy_eq]
    norm_num
  · exact rightInvariant_independent_of_e00 1 0 1

/-! ### 4. The encoding bridge: agreement, uniqueness, stability -/

/-- 桥下的一致性（中文）：在桥 `B` 下，右端 Stokes 位移等于左端产率比，且对任意
$e_{00}$ 成立。Under the bridge `B`, the right Stokes shift equals the left yield
ratio, for every `e00`. -/
theorem bridge_agreement (L : FluorPhos.LevelScheme) (e00 : ℝ)
    (B : RatioShiftBridge L) :
    rightInvariant B.lam e00 = leftInvariant L := by
  rw [rightInvariant_eq_two_lam, B.lam_eq, leftInvariant_eq_two_bridgeLam]

/-- 桥值的唯一性（中文）：对固定的左端方案 `L` 与任意 $e_{00}$，使右端位移等于左端
不变量的 $\lambda$ 恰为 `bridgeLam L`。This is what makes the encoding canonical.
    Uniqueness of the bridge value: for a fixed left scheme and any `e00`, the
    curvature making the right shift equal the left invariant is exactly
    `bridgeLam L`. -/
theorem bridgeLam_unique (L : FluorPhos.LevelScheme) (e00 lam : ℝ) :
    rightInvariant lam e00 = leftInvariant L ↔ lam = bridgeLam L := by
  rw [rightInvariant_eq_two_lam, leftInvariant_eq_two_bridgeLam]
  constructor <;> intro h <;> linarith

/-- 桥值严格为正的刻画（中文）：在左端卡片假设下，
`0 < bridgeLam L ↔ 0 < k_ISC ∧ 0 < k_P`。因此 `RatioShiftBridge.lam_pos` 正是
右端卡片 $\lambda>0$ 适用域在桥下的像，对应“系间窜越与磷光通道都开放”。
    Characterisation of strict positivity of the bridge value: under the left
    card's hypotheses, `0 < bridgeLam L ↔ 0 < k_ISC ∧ 0 < k_P`.  Thus
    `RatioShiftBridge.lam_pos` is exactly the image of the right card's
    $\lambda>0$ scope, i.e. both the intersystem-crossing and the
    phosphorescence channel are open. -/
theorem bridgeLam_pos_iff (L : FluorPhos.LevelScheme) :
    0 < bridgeLam L ↔ 0 < L.kISC ∧ 0 < L.kP := by
  unfold bridgeLam
  have hF : 0 < L.kF := L.kF_pos
  have hT : 0 < L.kP + L.kNR := L.t1Total_pos
  have h1 : 0 ≤ L.kISC / L.kF := div_nonneg L.kISC_nonneg (le_of_lt hF)
  have h2 : 0 ≤ L.kP / (L.kP + L.kNR) := div_nonneg L.kP_nonneg (le_of_lt hT)
  constructor
  · intro h
    have hprod : 0 < (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := by linarith
    have hk : 0 < L.kISC / L.kF := pos_of_mul_pos_left hprod h2
    have hp : 0 < L.kP / (L.kP + L.kNR) := pos_of_mul_pos_right hprod h1
    exact ⟨(div_pos_iff_of_pos_right hF).mp hk,
      (div_pos_iff_of_pos_right hT).mp hp⟩
  · rintro ⟨hkISC, hkP⟩
    have ha : 0 < L.kISC / L.kF := div_pos hkISC hF
    have hb : 0 < L.kP / (L.kP + L.kNR) := div_pos hkP hT
    have hprod : 0 < (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := mul_pos ha hb
    linarith

/-- 退化极限 $k_{ISC}=0$：桥值为零，两个不变量在 $\lambda=0$ 处仍然相等。
    Degenerate limit `kISC = 0`: the bridge value vanishes and the two
    invariants still agree at `λ = 0`. -/
theorem bridgeLam_eq_zero_of_kISC_zero (L : FluorPhos.LevelScheme)
    (h : L.kISC = 0) : bridgeLam L = 0 := by
  unfold bridgeLam
  rw [h]
  norm_num

/-- 退化极限 $k_P=0$：桥值为零，两个不变量在 $\lambda=0$ 处仍然相等。
    Degenerate limit `kP = 0`: the bridge value vanishes and the two invariants
    still agree at `λ = 0`. -/
theorem bridgeLam_eq_zero_of_kP_zero (L : FluorPhos.LevelScheme)
    (h : L.kP = 0) : bridgeLam L = 0 := by
  unfold bridgeLam
  rw [h]
  norm_num

/-- 退化时的桥一致性（中文）：若 $k_{ISC}=0$，则左端比值为零，右端在 $\lambda=0$ 的
位移也为零，故两不变量相等，但不存在满足 `lam_pos` 的桥（见 `bridgeLam_pos_iff`）。
    Degenerate bridge agreement: if `kISC = 0`, the left ratio is zero and the
    right shift at `λ = 0` is zero, so the two invariants agree, but no bridge
    with `lam_pos` exists (see `bridgeLam_pos_iff`). -/
theorem degenerate_agreement_of_kISC_zero (L : FluorPhos.LevelScheme) (e00 : ℝ)
    (h : L.kISC = 0) : rightInvariant 0 e00 = leftInvariant L := by
  rw [rightInvariant_eq_two_lam, leftInvariant_eq]
  rw [h]
  ring

/-- 退化时的桥一致性（$k_P=0$ 版本）。
    Degenerate bridge agreement (`kP = 0` version). -/
theorem degenerate_agreement_of_kP_zero (L : FluorPhos.LevelScheme) (e00 : ℝ)
    (h : L.kP = 0) : rightInvariant 0 e00 = leftInvariant L := by
  rw [rightInvariant_eq_two_lam, leftInvariant_eq]
  rw [h]
  ring

/-! ### 5. Bridge necessity: no S₁-only or T₁-only curvature -/

/-- 无 S₁ 单侧桥（中文）：不存在只依赖左端 S₁ 数据 $(k_F,k_{ISC},k_{IC})$ 的曲率规则
能对所有能级方案复现产率比。S1A 与 S1B 共享全部 S₁ 数据但比值不同（$1$ vs $1/2$），
故任何 $f(k_F,k_{ISC},k_{IC})$ 至多匹配其中一个。
    No S₁-only bridge: no curvature rule depending only on the left S₁ data
    $(k_F,k_{ISC},k_{IC})$ can reproduce the yield ratio for all level schemes.
    S1A and S1B share all S₁ data but have different ratios ($1$ vs $1/2$), so
    any $f(k_F,k_{ISC},k_{IC})$ can match at most one of them. -/
theorem no_s1_only_bridge (f : ℝ → ℝ → ℝ → ℝ) :
    ∃ L : FluorPhos.LevelScheme,
      rightInvariant (f L.kF L.kISC L.kIC) 0 ≠ leftInvariant L := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hA := h schemeS1A
  have hB := h schemeS1B
  rw [rightInvariant_eq_two_lam, leftInvariant_eq] at hA hB
  have harg : f schemeS1A.kF schemeS1A.kISC schemeS1A.kIC
      = f schemeS1B.kF schemeS1B.kISC schemeS1B.kIC := by
    simp [schemeS1A, schemeS1B]
  rw [harg] at hA
  have hA' : (schemeS1A.kISC / schemeS1A.kF) *
      (schemeS1A.kP / (schemeS1A.kP + schemeS1A.kNR)) = 1 := by
    norm_num [schemeS1A]
  have hB' : (schemeS1B.kISC / schemeS1B.kF) *
      (schemeS1B.kP / (schemeS1B.kP + schemeS1B.kNR)) = 1 / 2 := by
    norm_num [schemeS1B]
  rw [hA'] at hA
  rw [hB'] at hB
  linarith

/-- 无 T₁ 单侧桥（中文）：不存在只依赖左端 T₁ 数据 $(k_P,k_{NR})$ 的曲率规则能对
所有能级方案复现产率比。S1B 与 T1B 共享全部 T₁ 数据但比值不同（$1/2$ vs $1/4$）。
    No T₁-only bridge: no curvature rule depending only on the left T₁ data
    $(k_P,k_{NR})$ can reproduce the yield ratio for all level schemes.  S1B and
    T1B share all T₁ data but have different ratios ($1/2$ vs $1/4$). -/
theorem no_t1_only_bridge (f : ℝ → ℝ → ℝ) :
    ∃ L : FluorPhos.LevelScheme,
      rightInvariant (f L.kP L.kNR) 0 ≠ leftInvariant L := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hA := h schemeS1B
  have hB := h schemeT1B
  rw [rightInvariant_eq_two_lam, leftInvariant_eq] at hA hB
  have harg : f schemeS1B.kP schemeS1B.kNR = f schemeT1B.kP schemeT1B.kNR := by
    simp [schemeS1B, schemeT1B]
  rw [harg] at hA
  have hA' : (schemeS1B.kISC / schemeS1B.kF) *
      (schemeS1B.kP / (schemeS1B.kP + schemeS1B.kNR)) = 1 / 2 := by
    norm_num [schemeS1B]
  have hB' : (schemeT1B.kISC / schemeT1B.kF) *
      (schemeT1B.kP / (schemeT1B.kP + schemeT1B.kNR)) = 1 / 4 := by
    norm_num [schemeT1B]
  rw [hA'] at hA
  rw [hB'] at hB
  linarith

/-- 朴素 S₁ 单侧桥的具体失效（中文）：把曲率取为 $k_{ISC}/(2k_F)$ 时，S1B 的右端位移
为 $1$，但其产率比为 $1/2$。这一差异正来自被忽略的 T₁ 分支因子
$k_P/(k_P+k_{NR})=1/2$。
    Concrete failure of the naive S₁-only bridge: for curvature
    `kISC/(2*kF)`, the right shift of S1B is `1` while its yield ratio is `1/2`.
    The discrepancy is exactly the omitted T₁ branching factor
    $k_P/(k_P+k_{NR})=1/2$. -/
theorem naive_s1_bridge_fails :
    rightInvariant (schemeS1B.kISC / (2 * schemeS1B.kF)) 0 ≠ leftInvariant schemeS1B := by
  rw [rightInvariant_eq_two_lam, leftInvariant_eq]
  norm_num [schemeS1B]

/-- 无常数倍 S₁ 速率比桥（中文）：对任意常数 $c$，曲率规则
$\lambda=c\,(k_{ISC}/k_F)$ 都不能对所有能级方案复现产率比。S1A 与 S1B 共享
$k_{ISC}/k_F=1$ 但比值分别为 $1$ 与 $1/2$，故同一 $2c$ 至多匹配一个。
    No constant multiple of the S₁ rate ratio: for every constant $c$, the rule
    $\lambda=c\,(k_{ISC}/k_F)$ fails for some level scheme.  S1A and S1B share
    $k_{ISC}/k_F=1$ but have ratios $1$ and $1/2$, so the same $2c$ can match at
    most one of them. -/
theorem no_constant_s1_rate_bridge (c : ℝ) :
    ∃ L : FluorPhos.LevelScheme,
      rightInvariant (c * (L.kISC / L.kF)) 0 ≠ leftInvariant L := by
  by_cases hc : 2 * c = 1
  · refine ⟨schemeS1B, ?_⟩
    rw [rightInvariant_eq_two_lam, leftInvariant_eq]
    simp only [schemeS1B]
    intro h
    norm_num at h
    linarith
  · refine ⟨schemeS1A, ?_⟩
    rw [rightInvariant_eq_two_lam, leftInvariant_eq]
    simp only [schemeS1A]
    intro h
    norm_num at h
    exact hc h

/-- 无常数倍 T₁ 分支桥（中文）：对任意常数 $c$，曲率规则
$\lambda=c\,(k_P/(k_P+k_{NR}))$ 都不能对所有能级方案复现产率比。S1B 与 T1B
共享 T₁ 分支 $k_P/(k_P+k_{NR})=1/2$ 但比值分别为 $1/2$ 与 $1/4$。
    No constant multiple of the T₁ branching fraction: for every constant $c$,
    the rule $\lambda=c\,(k_P/(k_P+k_{NR}))$ fails for some level scheme.
    S1B and T1B share $k_P/(k_P+k_{NR})=1/2$ but have ratios $1/2$ and $1/4$. -/
theorem no_constant_t1_branch_bridge (c : ℝ) :
    ∃ L : FluorPhos.LevelScheme,
      rightInvariant (c * (L.kP / (L.kP + L.kNR))) 0 ≠ leftInvariant L := by
  by_cases hc : 2 * c = 1 / 2
  · refine ⟨schemeS1B, ?_⟩
    rw [rightInvariant_eq_two_lam, leftInvariant_eq]
    simp only [schemeS1B]
    intro h
    norm_num at h
    linarith
  · refine ⟨schemeT1B, ?_⟩
    rw [rightInvariant_eq_two_lam, leftInvariant_eq]
    simp only [schemeT1B]
    intro h
    ring_nf at h
    exact hc (by linarith)

/-! ### 6. Ranges of the two invariants -/

/-- 两个不变量的取值范围（中文）：左端产率比可取任意非负实数；右端位移可取任意实数
（在 $\lambda=s/2$ 处）。因此两个单参数不变量在数值上可以互相匹配，这正是“数学巧合”
而非化学同一性的来源；匹配的结构性约束由 `no_s1_only_bridge`、`no_t1_only_bridge`
与 `bridgeLam_unique` 给出。
    Ranges of the two invariants: the left ratio attains every nonnegative real,
    the right shift every real (at `λ = s/2`).  The two one-parameter invariants
    can therefore be matched numerically, which is exactly why the relation is a
    mathematical coincidence rather than a chemical identity; the structural
    constraints on the match are given by `no_s1_only_bridge`,
    `no_t1_only_bridge` and `bridgeLam_unique`. -/
theorem invariant_ranges :
    (∀ r : ℝ, 0 ≤ r → ∃ L : FluorPhos.LevelScheme, leftInvariant L = r) ∧
    (∀ s : ℝ, ∃ lam e00 : ℝ, rightInvariant lam e00 = s) := by
  constructor
  · intro r hr
    refine ⟨schemeRange r hr, ?_⟩
    rw [leftInvariant_eq]
    norm_num [schemeRange]
  · intro s
    refine ⟨s / 2, 0, ?_⟩
    rw [rightInvariant_eq_two_lam]
    ring

end ChemRelation
