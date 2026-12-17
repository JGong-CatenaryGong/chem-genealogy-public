import Definitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 桥引理 / Bridge lemmas

【中文】本文件证明线性扫描实现中的基本事实：CI 缝为空、交叉点能隙等于 `2|V|`、
能隙在右端约束域 `D` 上有统一的严格正下界（调用右端
`CISEAM.exists_pos_gap_of_seam_disjoint`）、左端 LZ 指数等于以该能隙表示的
`π Δ²/(2ħ|α|)`，以及漏斗风险率保持为正并随尝试速率严格递增。

[English] This file proves the basic facts of the linear-sweep realization: the CI seam is
empty, the crossing gap equals `2|V|`, the gap has a uniform strictly positive lower bound on
the right endpoint's compact domain `D` (using right
`CISEAM.exists_pos_gap_of_seam_disjoint`), the left LZ exponent equals `π Δ²/(2ħ|α|)` in
terms of that gap, and the funnel hazard stays positive and is strictly increasing in the
attempt rate.
-/

noncomputable section

namespace ChemRelation

open Real

/-! ## The linear-sweep Hamiltonian and its seam -/

/-- 线性扫描实现的 CI 缝为空（只要左端耦合 `V≠0`）：缝要求 `b(q)=V=0`。
    The CI seam of the linear-sweep realization is empty when `V≠0`, since seam membership
    requires `b(q)=V=0`. -/
theorem sweepSeam_eq_empty (V alpha : ℝ) (hV : V ≠ 0) :
    sweepSeam V alpha = ∅ := by
  ext q
  simp [sweepSeam, CISEAM.seam, sweepB, hV]

/-- 交叉点能隙等于 `2|V|`：右端由 `CISEAM.gap` 给出的 `ΔE(0)` 与 LZ 最小绝热能隙
`2|V|` 一致。
    The crossing gap equals `2|V|`: the right endpoint's `CISEAM.gap` at `0` agrees with
    the LZ minimum adiabatic gap `2|V|`. -/
theorem crossingGap_eq_two_abs (V alpha : ℝ) :
    crossingGap V alpha = 2 * |V| := by
  unfold crossingGap CISEAM.gap sweepA sweepB sweepD
  simp
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4, Real.sqrt_sq_eq_abs]

/-- 交叉点能隙严格为正（`V≠0`）。
    The crossing gap is strictly positive for `V≠0`. -/
theorem crossingGap_pos (V alpha : ℝ) (hV : V ≠ 0) : 0 < crossingGap V alpha := by
  rw [crossingGap_eq_two_abs]
  have hVabs : 0 < |V| := abs_pos.mpr hV
  nlinarith

/-- 交叉点能隙是线性扫描中一切 `q` 处能隙的下界。
    The crossing gap is a lower bound for the gap at every `q` along the linear sweep. -/
theorem crossingGap_le_gap (V alpha q : ℝ) :
    crossingGap V alpha ≤
      CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q := by
  rw [crossingGap_eq_two_abs]
  unfold CISEAM.gap sweepA sweepB sweepD
  have hle : (4 : ℝ) * V ^ 2 ≤
      (alpha * q / 2 - -(alpha * q / 2)) ^ 2 + 4 * V ^ 2 := by
    have hsq : 0 ≤ (alpha * q / 2 - -(alpha * q / 2)) ^ 2 := sq_nonneg _
    linarith
  have hsqrt := Real.sqrt_le_sqrt hle
  have hfour : Real.sqrt (4 * V ^ 2) = 2 * |V| := by
    have hsq : (4 : ℝ) * V ^ 2 = (2 * |V|) ^ 2 := by
      rw [show V ^ 2 = |V| ^ 2 by rw [sq_abs]]
      ring
    rw [hsq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * |V|)]
  rwa [hfour] at hsqrt

/-- 线性扫描中任意 `q` 处能隙严格为正（`V≠0`）。
    The gap at every `q` along the sweep is strictly positive for `V≠0`. -/
theorem gap_pos_of_bridge (V alpha q : ℝ) (hV : V ≠ 0) :
    0 < CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q := by
  have hle := crossingGap_le_gap V alpha q
  have hpos := crossingGap_pos V alpha hV
  linarith

/-- 线性扫描实现中任意 `q` 都不在 CI 缝上（`V≠0`）。
    No `q` along the linear sweep lies on the CI seam for `V≠0`. -/
theorem not_mem_sweepSeam (V alpha q : ℝ) (hV : V ≠ 0) :
    q ∉ sweepSeam V alpha := by
  rw [sweepSeam_eq_empty V alpha hV]
  simp

/-! ## Continuity of the sweep coefficients -/

/-- `sweepA alpha` 连续。
    `sweepA alpha` is continuous. -/
theorem continuous_sweepA (alpha : ℝ) : Continuous (sweepA alpha) := by
  unfold sweepA
  fun_prop

/-- `sweepB V` 连续。
    `sweepB V` is continuous. -/
theorem continuous_sweepB (V : ℝ) : Continuous (sweepB V) := by
  unfold sweepB
  fun_prop

/-- `sweepD alpha` 连续。
    `sweepD alpha` is continuous. -/
theorem continuous_sweepD (alpha : ℝ) : Continuous (sweepD alpha) := by
  unfold sweepD
  fun_prop

/-! ## The right endpoint's uniform-gap theorem on a compact domain -/

/-- 对任意紧致约束域 `D ⊆ ℝ`，线性扫描实现的右端模型满足
`CISEAM.exists_pos_gap_of_seam_disjoint` 的前提：系数连续、`D` 紧致、`D∩C=∅`。
    For every compact confined domain `D ⊆ ℝ`, the linear-sweep realization satisfies the
    hypotheses of `CISEAM.exists_pos_gap_of_seam_disjoint`: continuous coefficients,
    compact `D`, and `D∩C=∅`. -/
theorem uniform_gap_exists (V alpha : ℝ) (hV : V ≠ 0) {D : Set ℝ}
    (hcompact : IsCompact D) :
    ∃ ε > 0, ∀ q ∈ D,
      ε ≤ CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q := by
  have hdisj : D ∩ sweepSeam V alpha = ∅ := by
    rw [sweepSeam_eq_empty V alpha hV]
    simp
  exact CISEAM.exists_pos_gap_of_seam_disjoint
    (sweepA alpha) (sweepB V) (sweepD alpha)
    (continuous_sweepA alpha) (continuous_sweepB V) (continuous_sweepD alpha)
    hcompact hdisj

/-- 若交叉点 `0` 属于紧致域 `D`，则右端统一能隙下界 `ε` 不超过交叉点能隙
`2|V|`。
    If the crossing `0` lies in the compact domain `D`, the right uniform lower bound `ε`
    is at most the crossing gap `2|V|`. -/
theorem exists_uniform_gap_le_crossing (V alpha : ℝ) (hV : V ≠ 0) {D : Set ℝ}
    (hcompact : IsCompact D) (hzero : (0 : ℝ) ∈ D) :
    ∃ ε > 0, (∀ q ∈ D,
      ε ≤ CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q) ∧
      ε ≤ 2 * |V| := by
  rcases uniform_gap_exists V alpha hV hcompact with ⟨ε, hεpos, hεle⟩
  refine ⟨ε, hεpos, hεle, ?_⟩
  have hgap : CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) 0 = 2 * |V| := by
    simpa [crossingGap] using crossingGap_eq_two_abs V alpha
  have h := hεle 0 hzero
  rwa [hgap] at h

/-- 线性扫描实现中紧致域 `D` 上绝热能隙不可能为零：右端二分定理的“可达零能隙”
分支在该实现中被排除（前提是 `D` 任意，只需 `V≠0`）。
    In the linear-sweep realization the gap cannot vanish on any compact `D`; the
    accessible-zero-gap branch of the right dichotomy is excluded (for arbitrary `D`, as
    soon as `V≠0`). -/
theorem no_zero_gap_on_domain (V alpha : ℝ) (hV : V ≠ 0) (D : Set ℝ) :
    ¬ ∃ q ∈ D,
      CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q = 0 := by
  rintro ⟨q, _hqD, hq0⟩
  have hqseam : q ∈ sweepSeam V alpha := by
    rw [sweepSeam, CISEAM.seam_eq_zeroSet]
    exact hq0
  rw [sweepSeam_eq_empty V alpha hV] at hqseam
  exact hqseam

/-- 线性扫描实现中右端二分定理的正能隙分支成立、零能隙分支被排除。
    In the linear-sweep realization the positive-gap branch of the right endpoint's
    dichotomy holds and the accessible-zero-gap branch is excluded. -/
theorem dichotomy_positive_branch (V alpha : ℝ) (hV : V ≠ 0) {D : Set ℝ}
    (hcompact : IsCompact D) :
    (∃ ε > 0, ∀ q ∈ D,
      ε ≤ CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q) ∧
      ¬ (∃ q ∈ D,
        CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q = 0) := by
  have hdichotomy := CISEAM.seam_accessibility_dichotomy
    (sweepA alpha) (sweepB V) (sweepD alpha)
    (continuous_sweepA alpha) (continuous_sweepB V) (continuous_sweepD alpha)
    hcompact
  have hno := no_zero_gap_on_domain V alpha hV D
  constructor
  · rcases hdichotomy with hpos | hzero
    · exact hpos
    · exact False.elim (hno hzero)
  · exact hno

/-! ## Relating the left LZ exponent and hazard to the right gap -/

/-- 左端 LZ 指数等于以右端交叉点绝热能隙表示的 `π Δ²/(2ħ|α|)`。
    The left LZ exponent equals `π Δ²/(2ħ|α|)` in terms of the right endpoint's crossing
    gap `Δ`. -/
theorem gammaOf_eq_gap_formula (V hbar alpha : ℝ)
    (_hhbar : 0 < hbar) (_halpha : |alpha| > 0) :
    AIEDYN.gammaOf V hbar alpha =
      lzExponentOfGap hbar alpha (crossingGap V alpha) := by
  unfold AIEDYN.gammaOf lzExponentOfGap
  rw [crossingGap_eq_two_abs]
  have hsquare : (2 * |V|) ^ 2 = 4 * V ^ 2 := by
    rw [show V ^ 2 = |V| ^ 2 by rw [sq_abs]]
    ring
  rw [hsquare]
  have hbar0 : hbar ≠ 0 := ne_of_gt _hhbar
  have halpha0 : |alpha| ≠ 0 := ne_of_gt _halpha
  field_simp [hbar0, halpha0]
  ring

/-- 以交叉点能隙表示 LZ 指数时，它对能隙单调不减（在非负能隙上）。
    The gap representation of the LZ exponent is monotone nondecreasing in a nonnegative gap. -/
theorem lzExponentOfGap_mono (hbar alpha : ℝ) (hhbar : 0 < hbar)
    (_halpha : |alpha| > 0) {d1 d2 : ℝ} (hd1 : 0 ≤ d1) (hle : d1 ≤ d2) :
    lzExponentOfGap hbar alpha d1 ≤ lzExponentOfGap hbar alpha d2 := by
  unfold lzExponentOfGap
  have hsq : d1 ^ 2 ≤ d2 ^ 2 := pow_le_pow_left₀ hd1 hle 2
  have hnum : Real.pi * d1 ^ 2 ≤ Real.pi * d2 ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt Real.pi_pos)
  exact div_le_div_of_nonneg_right hnum
    (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hhbar)) (abs_nonneg alpha))

/-- 以交叉点能隙表示左端每次尝试的选定通过概率：`1-exp(-(π Δ²/(2ħ|α|)))`。
    The left per-attempt passage probability expressed through the crossing gap. -/
theorem passageProb_eq_gap_formula (V hbar alpha : ℝ)
    (hhbar : 0 < hbar) (halpha : |alpha| > 0) :
    AIEDYN.passageProb (AIEDYN.gammaOf V hbar alpha) =
      1 - Real.exp (-(lzExponentOfGap hbar alpha (crossingGap V alpha))) := by
  unfold AIEDYN.passageProb AIEDYN.pdia
  rw [gammaOf_eq_gap_formula V hbar alpha hhbar halpha]

/-- 以交叉点能隙表示左端漏斗风险率。
    The left funnel hazard expressed through the crossing gap. -/
theorem funnelHazard_eq_gap_formula (V hbar alpha nu : ℝ)
    (hhbar : 0 < hbar) (halpha : |alpha| > 0) :
    AIEDYN.funnelHazard nu (AIEDYN.gammaOf V hbar alpha) =
      funnelHazardOfGap nu hbar alpha (crossingGap V alpha) := by
  unfold funnelHazardOfGap
  rw [AIEDYN.funnelHazard_eq_exp, gammaOf_eq_gap_formula V hbar alpha hhbar halpha]

/-- 交叉点能隙为正时，左端 LZ 指数和漏斗风险率均为正。
    With a positive crossing gap, the left LZ exponent and funnel hazard are positive. -/
theorem gammaOf_pos_of_bridge (V hbar alpha : ℝ)
    (hV : V ≠ 0) (hhbar : 0 < hbar) (halpha : |alpha| > 0) :
    0 < AIEDYN.gammaOf V hbar alpha :=
  AIEDYN.gammaOf_pos hV hhbar halpha

/-- 右端统一能隙下界 `ε` 与 `ε≤2|V|` 的联合结论，并把它转成左端漏斗风险率的下界：
`ν(1-exp(-(π ε²/(2ħ|α|)))) ≤ k_f`。这是本关系从右端静态能隙定理到左端风险率的
定量转移；它不把右端静态能隙等同于左端动力学，只使用 `ε≤ΔE(0)=2|V|` 与
LZ 指数的能隙表示。
    Joint conclusion of the right uniform gap lower bound `ε` and `ε≤2|V|`, together with
    its transfer to a lower bound on the left funnel hazard:
`ν(1-exp(-(π ε²/(2ħ|α|)))) ≤ k_f`. This is the quantitative transfer from the right
    static gap theorem to the left hazard; it does not identify the right static gap with
    the left dynamics, using only `ε≤ΔE(0)=2|V|` and the gap representation of the LZ
    exponent. -/
theorem exists_uniform_gap_and_hazard_lower_bound
    (V hbar alpha nu : ℝ) (hV : V ≠ 0) (hhbar : 0 < hbar)
    (halpha : |alpha| > 0) (hnu : 0 < nu) {D : Set ℝ}
    (hcompact : IsCompact D) (hzero : (0 : ℝ) ∈ D) :
    ∃ ε > 0,
      (∀ q ∈ D, ε ≤ CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q) ∧
      ε ≤ 2 * |V| ∧
      nu * (1 - Real.exp (-(Real.pi * ε ^ 2 / (2 * hbar * |alpha|)))) ≤
        AIEDYN.funnelHazard nu (AIEDYN.gammaOf V hbar alpha) := by
  rcases exists_uniform_gap_le_crossing V alpha hV hcompact hzero with
    ⟨ε, hεpos, hεle, hεcross⟩
  refine ⟨ε, hεpos, hεle, hεcross, ?_⟩
  have hε_le_gap : ε ≤ crossingGap V alpha := by
    simpa [crossingGap] using hεle 0 hzero
  have hmono := lzExponentOfGap_mono hbar alpha hhbar halpha
    (le_of_lt hεpos) hε_le_gap
  have hgamma := gammaOf_eq_gap_formula V hbar alpha hhbar halpha
  have hexp : Real.exp (-(AIEDYN.gammaOf V hbar alpha)) ≤
      Real.exp (-(Real.pi * ε ^ 2 / (2 * hbar * |alpha|))) := by
    apply Real.exp_le_exp.mpr
    have hle_gamma : Real.pi * ε ^ 2 / (2 * hbar * |alpha|) ≤
        AIEDYN.gammaOf V hbar alpha := by
      rw [hgamma]
      exact hmono
    linarith
  have hprob : 1 - Real.exp (-(Real.pi * ε ^ 2 / (2 * hbar * |alpha|))) ≤
      1 - Real.exp (-(AIEDYN.gammaOf V hbar alpha)) := by
    linarith
  rw [AIEDYN.funnelHazard_eq_exp]
  exact mul_le_mul_of_nonneg_left hprob (le_of_lt hnu)

/-- 桥前提 `LinearSweepBridge` 下，左端漏斗风险率为正。
    Under the bridge `LinearSweepBridge`, the left funnel hazard is positive. -/
theorem funnelHazard_pos_of_bridge (V hbar alpha nu : ℝ)
    (hV : V ≠ 0) (hhbar : 0 < hbar) (halpha : |alpha| > 0) (hnu : 0 < nu) :
    0 < AIEDYN.funnelHazard nu (AIEDYN.gammaOf V hbar alpha) :=
  AIEDYN.funnelHazard_pos hnu (AIEDYN.gammaOf_pos hV hhbar halpha)

/-- 桥前提 `LinearSweepBridge` 下，固定 `γ` 时左端风险率随尝试速率严格递增。
    Under the bridge, the left hazard is strictly increasing in the attempt rate at fixed
    `γ`. -/
theorem hazard_order_of_bridge (V hbar alpha : ℝ)
    (hV : V ≠ 0) (hhbar : 0 < hbar) (halpha : |alpha| > 0)
    {nuAgg nuSol : ℝ} (hnuAgg : 0 < nuAgg) (hlt : nuAgg < nuSol) :
    AIEDYN.funnelHazard nuAgg (AIEDYN.gammaOf V hbar alpha) <
      AIEDYN.funnelHazard nuSol (AIEDYN.gammaOf V hbar alpha) :=
  AIEDYN.hazard_agg_lt_sol (AIEDYN.gammaOf_pos hV hhbar halpha) hnuAgg hlt

end ChemRelation

end
