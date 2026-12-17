/-
  Statements for the relation between TH-000233 (DECAYID: structural
  identifiability of an ordered two-exponential fluorescence decay) and
  TH-000239 (EXCIMERKIN: dynamic excimer formation and delayed long-wavelength
  emission).

  The main theorem `ChemRelation.Result` proves a trace-level conditional
  composition on the total excited-state population `N_M + N_D`, together with
  a no-go for the direct excimer channel:

  * on the positive nondegenerate domain, `totalOnLeft r` is left-admissible
    exactly when `k_D < k_M`;
  * under `k_D < k_M`, left admissibility holds, the left trace equals the
    total population, and `DECAYID.main_uniqueness` identifies any admissible
    left representation of that total trace as `totalOnLeft r`;
  * conversely, every left-admissible trace is the total population of a
    positive right model satisfying `k_D < k_M`;
  * the excimer channel alone has zero initial value and positive initial
    slope, is represented by a *signed* left record with negative fast
    amplitude, and is never equal to a left-admissible trace.

  本文件给出 TH-000233（DECAYID：有序双指数荧光衰减的结构可识别性）与
  TH-000239（EXCIMERKIN：动态激基缔合物形成与延迟长波发射）之间关系的主声明。
  主定理 `ChemRelation.Result` 证明总激发态布居 `N_M + N_D` 上的轨迹层条件组合，
  并给出单个激基缔合物通道的禁阻：

  * 在正参数非简并域上，`totalOnLeft r` 左可容许当且仅当 `k_D < k_M`；
  * 在 `k_D < k_M` 下左可容许性成立、左轨迹等于总布居，且
    `DECAYID.main_uniqueness` 把该总轨迹的任一左可容许表示识别为
    `totalOnLeft r`；
  * 反之，每条左可容许轨迹都是某个满足 `k_D < k_M` 的正参数右模型的总布居；
  * 单个激基缔合物通道初值为零、初始斜率为正，由快振幅为负的*带符号*左记录
    表示，且永不等于左可容许轨迹。
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

open DECAYID EXCIMERKIN

noncomputable section

/-- **Main declaration: conditional composition of ordered two-exponential
    identifiability with the irreversible dynamic-excimer model on the total
    excited-state population.**

Let `r = (N_0, k_M, k_f[M], k_D)` be the positive nondegenerate right-hand
parameter record (`N_0,k_M,k_f[M],k_D > 0`, `Γ = k_M + k_f[M] ≠ k_D`).  Then:

1. `totalOnLeft r` is left-admissible exactly when `k_D < k_M`;
2. under `k_D < k_M`, the total population `N_M + N_D` equals
   `DECAYID.trace (totalOnLeft r)`, and any left-admissible ordered
   two-exponential trace equal to this total population is `totalOnLeft r`
   (`DECAYID.main_uniqueness`);
3. every left-admissible ordered two-exponential record is the total
   population of a positive right model satisfying `k_D < k_M` (inverse bridge
   `rightOfLeft`);
4. the excimer channel alone is the left trace of the *signed* record
   `excimerOnLeft r`, whose fast amplitude is negative; it is not
   left-admissible and no left-admissible trace equals it on all `t ≥ 0`;
5. the same no-go holds for the degenerate excimer channel;
6. left-admissible traces have strictly negative initial derivative, whereas
   the nondegenerate excimer channel has strictly positive initial derivative.

The theorem is a trace-level conditional composition.  It does not claim that
the left intensity and the right total population are the same physical
observable, that the left components are the right monomer/excimer species, or
that the full parameter tuples of the two theories are equivalent.

  **主声明：有序双指数结构可识别性与不可逆动态激基缔合物模型在总激发态布居上的
  条件组合。**

  设 `r = (N_0, k_M, k_f[M], k_D)` 为正参数非简并右参数记录
  （`N_0,k_M,k_f[M],k_D > 0`、`Γ = k_M + k_f[M] ≠ k_D`）。则：

  1. `totalOnLeft r` 左可容许当且仅当 `k_D < k_M`；
  2. 在 `k_D < k_M` 下，总布居 `N_M + N_D` 等于
     `DECAYID.trace (totalOnLeft r)`，且任一等于该总布居的左可容许有序双指数轨迹
     都等于 `totalOnLeft r`（`DECAYID.main_uniqueness`）；
  3. 每条左可容许有序双指数记录都是某个满足 `k_D < k_M` 的正参数右模型的总布居
     （逆桥 `rightOfLeft`）；
  4. 单个激基缔合物通道是*带符号*记录 `excimerOnLeft r` 的左轨迹，其快振幅为负；
     它不左可容许，且不存在在所有 `t ≥ 0` 上等于它的左可容许轨迹；
  5. 同一禁阻对简并激基缔合物通道成立；
  6. 左可容许轨迹的初始导数严格为负，而非简并激基缔合物通道的初始导数严格为正。

  该定理是轨迹层条件组合。它不声称左强度与右总布居是同一物理观测量，不声称左
  组分就是右单体/激基缔合物物种，也不声称两个理论的完整参数元组等价。 -/
theorem Result (r : RightParams)
    (hN0 : 0 < r.N0) (hkM : 0 < r.kM) (hkf : 0 < r.kfM) (hkD : 0 < r.kD)
    (hne : gammaOf r ≠ r.kD) :
    (DECAYID.Admissible (totalOnLeft r) ↔ r.kD < r.kM) ∧
    (r.kD < r.kM →
      DECAYID.Admissible (totalOnLeft r) ∧
      (∀ t : ℝ, DECAYID.trace (totalOnLeft r) t = totalExcitedPopulation r t) ∧
      (∀ q : DECAYID.TwoExp, DECAYID.Admissible q →
        (∀ t : ℝ, 0 ≤ t → DECAYID.trace q t = totalExcitedPopulation r t) →
        q = totalOnLeft r)) ∧
    (∀ p : DECAYID.TwoExp, DECAYID.Admissible p →
      ∃ r' : RightParams,
        0 < r'.N0 ∧ 0 < r'.kM ∧ 0 < r'.kfM ∧ 0 < r'.kD ∧
        gammaOf r' ≠ r'.kD ∧ r'.kD < r'.kM ∧
        (∀ t : ℝ, totalExcitedPopulation r' t = DECAYID.trace p t) ∧
        totalOnLeft r' = p) ∧
    ((∀ t : ℝ, DECAYID.trace (excimerOnLeft r) t =
        EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD t) ∧
      (excimerOnLeft r).af < 0 ∧
      ¬ DECAYID.Admissible (excimerOnLeft r) ∧
      (∀ p : DECAYID.TwoExp, DECAYID.Admissible p →
        ¬ (∀ t : ℝ, 0 ≤ t → DECAYID.trace p t =
          EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD t)) ∧
      (∀ p : DECAYID.TwoExp, DECAYID.Admissible p →
        ¬ (∀ t : ℝ, 0 ≤ t → DECAYID.trace p t =
          EXCIMERKIN.excimerPopulationDeg r.N0 r.kfM (gammaOf r) t))) ∧
    ((∀ p : DECAYID.TwoExp, DECAYID.Admissible p →
        deriv (DECAYID.trace p) 0 < 0) ∧
      0 < deriv (EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD) 0) := by
  refine ⟨totalOnLeft_admissible_iff r hN0 hkM hkf hkD hne, ?_, ?_, ?_, ?_⟩
  · intro hbridge
    refine ⟨(totalOnLeft_admissible_iff r hN0 hkM hkf hkD hne).mpr hbridge,
      (fun t => totalOnLeft_trace r hne t), ?_⟩
    intro q hq hq_trace
    exact totalOnLeft_unique r hN0 hkM hkf hkD hne hbridge q hq hq_trace
  · intro p hp
    exact left_realized_by_right p hp
  · refine ⟨excimerOnLeft_trace r hne, ?_, ?_, ?_, ?_⟩
    · exact excimerOnLeft_fast_negative r hN0 hkf hne
    · exact excimerOnLeft_not_admissible r hN0 hkf hne
    · exact no_left_admissible_eq_excimer r hN0 hkf hne
    · intro p hp
      exact no_left_admissible_eq_excimerDeg r p hp
  · refine ⟨fun p hp => left_trace_deriv_zero_neg p hp, ?_⟩
    exact right_excimer_deriv_zero_pos r hN0 hkf hne

namespace Witness

open ChemRelation

noncomputable section

/-- Concrete positive nondegenerate right witness: `N_0 = 1`, `k_M = 2`,
    `k_f[M] = 1`, `k_D = 1`, so `Γ = 3 > 1 = k_D` and `k_D < k_M`.

    具体正参数非简并右见证：`N_0 = 1`、`k_M = 2`、`k_f[M] = 1`、`k_D = 1`，
    从而 `Γ = 3 > 1 = k_D` 且 `k_D < k_M`。 -/
def witnessRight : RightParams where
  N0 := 1
  kM := 2
  kfM := 1
  kD := 1

/-- The witness formation-enhanced rate is `Γ = 3`. -/
lemma witnessRight_gamma : gammaOf witnessRight = 3 := by
  norm_num [witnessRight, gammaOf, EXCIMERKIN.gamma]

/-- The witness is nondegenerate: `Γ = 3 ≠ 1 = k_D`. -/
lemma witnessRight_nondegenerate : gammaOf witnessRight ≠ witnessRight.kD := by
  norm_num [witnessRight, gammaOf, EXCIMERKIN.gamma]

/-- **Nonempty concrete witness.**  The witness satisfies all hypotheses of
    `ChemRelation.Result`; its induced left record is
    `(a_f, a_s, λ_f, λ_s) = (1/2, 1/2, 3, 1)`, which is left-admissible and has
    the total trace `N_M + N_D = (1/2)e^{-3t} + (1/2)e^{-t}`.  The direct
    excimer channel has signed record `(-1/2, 1/2, 3, 1)`, zero initial value
    and positive initial slope.  This shows the bridge conclusion is nonempty
    and the direct-channel obstruction is witnessed.

    **非空具体见证。** 该见证满足 `ChemRelation.Result` 的全部假设；其诱导左记录为
    `(a_f, a_s, λ_f, λ_s) = (1/2, 1/2, 3, 1)`，左可容许且总轨迹为
    `N_M + N_D = (1/2)e^{-3t} + (1/2)e^{-t}`。单个激基缔合物通道的带符号记录为
    `(-1/2, 1/2, 3, 1)`，初值为零、初始斜率为正。这表明桥结论非空且直接通道禁阻
    有具体见证。 -/
theorem witness_Result :
    DECAYID.Admissible (totalOnLeft witnessRight) ∧
    totalOnLeft witnessRight =
      { af := (1 / 2 : ℝ), as := (1 / 2 : ℝ), lf := 3, ls := 1 } ∧
    (∀ t : ℝ, DECAYID.trace (totalOnLeft witnessRight) t =
      totalExcitedPopulation witnessRight t) ∧
    (excimerOnLeft witnessRight).af = -(1 / 2 : ℝ) ∧
    ¬ DECAYID.Admissible (excimerOnLeft witnessRight) ∧
    totalExcitedPopulation witnessRight 0 = 1 ∧
    EXCIMERKIN.excimerPopulationNondeg 1 2 1 1 0 = 0 := by
  have hlt : witnessRight.kD < gammaOf witnessRight := by
    norm_num [witnessRight, gammaOf, EXCIMERKIN.gamma]
  have hne : gammaOf witnessRight ≠ witnessRight.kD := witnessRight_nondegenerate
  have hbridge : witnessRight.kD < witnessRight.kM := by
    norm_num [witnessRight]
  have hres := Result witnessRight (by norm_num [witnessRight])
    (by norm_num [witnessRight]) (by norm_num [witnessRight])
    (by norm_num [witnessRight]) hne
  refine ⟨hres.1.mpr hbridge, ?_, (hres.2.1 hbridge).2.1, ?_, ?_, ?_, ?_⟩
  · rw [totalOnLeft_of_fastGamma witnessRight hlt]
    norm_num [witnessRight, gammaOf, EXCIMERKIN.gamma]
  · rw [excimerOnLeft_of_fastGamma witnessRight hlt]
    norm_num [witnessRight, gammaOf, EXCIMERKIN.gamma]
  · exact excimerOnLeft_not_admissible witnessRight
      (by norm_num [witnessRight]) (by norm_num [witnessRight]) hne
  · simp [totalExcitedPopulation, witnessRight, EXCIMERKIN.monomerPopulation,
      EXCIMERKIN.excimerPopulationNondeg, EXCIMERKIN.gamma]
  · exact EXCIMERKIN.excimerPopulationNondeg_zero 1 2 1 1
      (by norm_num [EXCIMERKIN.gamma])
/-- A second positive nondegenerate right parameter record with the same
    excimer-channel trace as `witnessRight`: `N_0 = 2`, `k_M = 5/2`,
    `k_f[M] = 1/2`, `k_D = 1`.  It has the same `Γ = 3`, the same product
    `N_0 k_f[M] = 1` and the same `k_D = 1`, hence the same `N_D` formula, but
    different parameters.  This shows that the direct excimer trace alone does
    not determine the right parameter tuple and that transferring the left
    ordered-quadruple uniqueness to the right parameters requires more than
    the excimer channel.

    另一个正参数非简并右记录，具有与 `witnessRight` 相同的激基缔合物通道轨迹：
    `N_0 = 2`、`k_M = 5/2`、`k_f[M] = 1/2`、`k_D = 1`。它保持 `Γ = 3`、乘积
    `N_0 k_f[M] = 1` 和 `k_D = 1` 不变，故 `N_D` 公式相同但参数不同。这表明单个
    激基缔合物轨迹不决定右参数元组，也表明把左有序四元组唯一性搬到右参数上需要
    超出激基缔合物通道的信息。 -/
def witnessRightAlt : RightParams where
  N0 := 2
  kM := 5 / 2
  kfM := 1 / 2
  kD := 1

/-- **Direct-channel parameter non-identifiability witness.**  The two distinct
    positive right records `witnessRight` and `witnessRightAlt` have identical
    excimer-channel traces for all times, although their parameter tuples
    differ (`N_0 = 1` versus `N_0 = 2`).  Thus the left ordered-quadruple
    uniqueness is not a statement about the full right parameter tuple.

    **直接通道参数不可识别性见证。** 两个不同的正参数右记录 `witnessRight` 与
    `witnessRightAlt` 在所有时刻具有相同的激基缔合物通道轨迹，但参数元组不同
    （`N_0 = 1` 对 `N_0 = 2`）。因此左有序四元组唯一性不是关于右完整参数元组的
    陈述。 -/
theorem witness_direct_parameter_gauge :
    witnessRight.N0 ≠ witnessRightAlt.N0 ∧
    (∀ t : ℝ,
      EXCIMERKIN.excimerPopulationNondeg witnessRight.N0 witnessRight.kM
        witnessRight.kfM witnessRight.kD t =
      EXCIMERKIN.excimerPopulationNondeg witnessRightAlt.N0 witnessRightAlt.kM
        witnessRightAlt.kfM witnessRightAlt.kD t) := by
  constructor
  · norm_num [witnessRight, witnessRightAlt]
  · intro t
    unfold EXCIMERKIN.excimerPopulationNondeg EXCIMERKIN.gamma
    norm_num [witnessRight, witnessRightAlt]

/-- Concrete left-to-right realization: the left witness
    `DECAYID.witness = (2, 1, 3, 1)` is realized by the positive right model
    `(N_0, k_M, k_f[M], k_D) = (3, 7/3, 2/3, 1)`, which has `Γ = 3` and
    `k_D = 1 < 7/3 = k_M`.  Its total excited-state population equals
    `2e^{-3t} + e^{-t}`.

    具体左到右实现：左见证 `DECAYID.witness = (2, 1, 3, 1)` 由正参数右模型
    `(N_0, k_M, k_f[M], k_D) = (3, 7/3, 2/3, 1)` 实现，其 `Γ = 3` 且
    `k_D = 1 < 7/3 = k_M`。其总激发态布居等于 `2e^{-3t} + e^{-t}`。 -/
lemma witness_left_realization :
    (rightOfLeft DECAYID.witness).N0 = 3 ∧
    (rightOfLeft DECAYID.witness).kM = 7 / 3 ∧
    (rightOfLeft DECAYID.witness).kfM = 2 / 3 ∧
    (rightOfLeft DECAYID.witness).kD = 1 ∧
    totalOnLeft (rightOfLeft DECAYID.witness) = DECAYID.witness := by
  refine ⟨?_, ?_, ?_, ?_, rightOfLeft_totalOnLeft DECAYID.witness
    DECAYID.witness_admissible⟩
  · norm_num [rightOfLeft, DECAYID.witness]
  · norm_num [rightOfLeft, DECAYID.witness]
  · norm_num [rightOfLeft, DECAYID.witness]
  · rfl

end

end Witness

end

end ChemRelation
