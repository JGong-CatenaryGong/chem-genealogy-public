/-
  Main declarations for the relation between TH-000240 (Two-Site Frenkel
  Exciton Bright and Dark State Selection) and TH-000232 (Photon-Counting
  Quantum Yield of a Single Prompt Emitting State).

  [English] `ChemRelation.Result` composes the left bright/dark radiative-rate
  selection rules with the right photon-counting quantum-yield law through the
  explicit bridge `kr = brightRate κ μ`, an added homogeneous nonradiative
  rate `knr ≥ 0`, and the single-channel applicability of the right model.  It
  proves the bright/monomer yield ordering, its strictness precisely when
  `knr > 0`, the ideal-limit saturation at `knr = 0`, the dark-channel
  exclusion from the right `kr > 0` domain together with its definitional
  yield `0`, and the exact yield difference.  The antiparallel orientation is
  treated by `ChemRelation.Result_antiparallel`.

  [中文] `ChemRelation.Result` 通过显式桥 `kr = brightRate κ μ`、新增均质非
  辐射速率 `knr ≥ 0` 以及右工件单通道适用性，把左工件亮/暗辐射速率选择定则与
  右工件光子计数量子产率律复合起来。它证明亮通道/单体参考的产率次序、其严格性
  恰在 `knr > 0` 时成立、`knr = 0` 时的理想极限饱和、暗通道被排除在右工件
  `kr > 0` 定义域之外及其定义性产率 `0`，以及精确产率差。反平行取向由
  `ChemRelation.Result_antiparallel` 处理。
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- **Primary result (conditional composition).**  Let `kappa > 0` be the left
    radiative proportionality constant, `mu` a three-component transition
    dipole with `0 < |μ|²`, `N0 > 0` the initial excited-state population, and
    `knr ≥ 0` the added homogeneous nonradiative rate shared by the bright
    lane, the monomer reference, and the dark lane.  Assume the single-channel
    bridge: the right single prompt emitting state is the selected left
    Frenkel eigenchannel with `kr = brightRate κ μ`, and the left dark-channel
    rate is `0`.  Then:

    1. the left parallel selection rules hold and `brightRate = 2*monomerRef`,
       `darkRate = 0`;
    2. the composed bright yield equals `kr/(kr+knr)` at `kr = brightRate`, the
       monomer-reference yield equals `kr/(kr+knr)` at `kr = monomerRef`, and
       the dark yield is `0`;
    3. the bright yield is positive, and the monomer yield is at most the
       bright yield; it is strictly smaller exactly when `knr > 0`;
    4. at `knr = 0` both ideal yields equal `1`, so the factor-of-two radiative
       enhancement is invisible to the ideal quantum yield, while the dark
       channel stays at `0` and remains distinguishable;
    5. the right-hand identities `Φ = kr τ`, `N_γ = N0 kr/(kr+knr)` and
       `kr = Φ/τ` hold at the bright channel;
    6. the exact difference is
       `Φ_bright - Φ_monomer = monomerRef * knr /
         ((brightRate + knr)(monomerRef + knr))`;
    7. the dark channel has `kr = 0`, so the right hypothesis `kr > 0` fails.

    The bridge hypotheses are explicit and are not theorems of either accepted
    artifact; the result is a conditional composition, not an equivalence of
    the two theories.

    **主结果（条件组合）。** 设 `kappa > 0` 为左工件辐射比例常数，`mu` 为满足
    `0 < |μ|²` 的三分量跃迁偶极，`N0 > 0` 为初始激发态布居，`knr ≥ 0` 为亮
    通道、单体参考与暗通道共享的新增均质非辐射速率。假设单通道桥：右工件单一
    瞬时发光态即选定的左 Frenkel 本征通道，`kr = brightRate κ μ`，且左工件
    暗通道速率为 `0`。则：

    1. 左工件平行选择定则成立，`brightRate = 2*monomerRef`、`darkRate = 0`；
    2. 复合亮通道产率等于 `kr/(kr+knr)`（在 `kr = brightRate` 处），单体参考
       产率等于 `kr/(kr+knr)`（在 `kr = monomerRef` 处），暗通道产率为 `0`；
    3. 亮通道产率为正，单体参考产率不超过亮通道产率；严格小于恰好当
       `knr > 0`；
    4. `knr = 0` 时两个理想产率均为 `1`，因子二的辐射增强对理想量子产率不可
       见，而暗通道仍为 `0` 并与亮通道可区分；
    5. 右工件恒等式 `Φ = kr τ`、`N_γ = N0 kr/(kr+knr)` 与 `kr = Φ/τ` 在
       亮通道处成立；
    6. 精确差值为
       `Φ_bright - Φ_monomer = monomerRef * knr /
         ((brightRate + knr)(monomerRef + knr))`；
    7. 暗通道 `kr = 0`，右工件假设 `kr > 0` 失效。

    桥假设均为显式，不由任一方已接受工件证明；本结果是条件组合，不是两条理论
    的等价。 -/
theorem Result {kappa : ℝ} {mu : Dipole} {N0 knr : ℝ}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hN0 : 0 < N0) (hknr : 0 ≤ knr) :
    (FRENKEL2.ParallelRadiativeSelection kappa mu ∧
     brightRate kappa mu = 2 * monomerRef kappa mu ∧
     darkRate kappa mu = 0 ∧
     0 < brightRate kappa mu ∧
     0 < monomerRef kappa mu) ∧
    (brightYield N0 kappa knr mu =
        brightRate kappa mu / (brightRate kappa mu + knr) ∧
     monomerYield N0 kappa knr mu =
        monomerRef kappa mu / (monomerRef kappa mu + knr) ∧
     darkYield N0 kappa knr mu = 0 ∧
     0 < brightYield N0 kappa knr mu ∧
     brightYield N0 kappa knr mu =
        brightRate kappa mu * PHOTONQY.lifetime (brightRate kappa mu) knr ∧
     PHOTONQY.photonCount N0 (brightRate kappa mu) knr =
        N0 * brightRate kappa mu / (brightRate kappa mu + knr) ∧
     brightRate kappa mu =
        PHOTONQY.radiativeRateFromYield
          (PHOTONQY.quantumYield N0 (brightRate kappa mu) knr)
          (PHOTONQY.lifetime (brightRate kappa mu) knr)) ∧
    (monomerYield N0 kappa knr mu ≤ brightYield N0 kappa knr mu ∧
     (0 < knr →
        monomerYield N0 kappa knr mu < brightYield N0 kappa knr mu) ∧
     (knr = 0 → brightYield N0 kappa knr mu = 1 ∧
        monomerYield N0 kappa knr mu = 1) ∧
     darkYield N0 kappa knr mu < brightYield N0 kappa knr mu ∧
     (brightYield N0 kappa knr mu - monomerYield N0 kappa knr mu =
        monomerRef kappa mu * knr /
          ((brightRate kappa mu + knr) *
            (monomerRef kappa mu + knr)))) ∧
    (¬ (0 < darkRate kappa mu)) :=
  resultCore hκ hμ hN0 hknr

/-- **Antiparallel orientation.**  The left selection theorem for
    `μ_1 = -μ_2 = μ` exchanges the bright and dark labels; since the
    antiparallel bright rate is again `2*monomerRef` and the antiparallel dark
    rate is again `0`, the composed quantum-yield structure is identical, with
    `Φ_antiBright = Φ_parallelBright` and `Φ_antiDark = Φ_parallelDark = 0`.

    **反平行取向。** 左工件对 `μ_1 = -μ_2 = μ` 的选择定理交换亮/暗标签；由于
    反平行亮速率仍为 `2*monomerRef`，反平行暗速率仍为 `0`，复合量子产率结构
    完全相同：`Φ_antiBright = Φ_parallelBright`，且
    `Φ_antiDark = Φ_parallelDark = 0`。 -/
theorem Result_antiparallel {kappa : ℝ} {mu : Dipole} {N0 knr : ℝ}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hN0 : 0 < N0) (hknr : 0 ≤ knr) :
    (FRENKEL2.AntiparallelRadiativeSelection kappa mu ∧
     antiBrightRate kappa mu = 2 * monomerRef kappa mu ∧
     antiDarkRate kappa mu = 0 ∧
     0 < antiBrightRate kappa mu) ∧
    (antiBrightYield N0 kappa knr mu =
        antiBrightRate kappa mu / (antiBrightRate kappa mu + knr) ∧
     antiDarkYield N0 kappa knr mu = 0 ∧
     0 < antiBrightYield N0 kappa knr mu) ∧
    (antiBrightYield N0 kappa knr mu =
        brightYield N0 kappa knr mu ∧
     antiDarkYield N0 kappa knr mu =
        darkYield N0 kappa knr mu ∧
     antiDarkYield N0 kappa knr mu < antiBrightYield N0 kappa knr mu) :=
  antiparallelResultCore hκ hμ hN0 hknr

/-- **Compatibility boundary: the dark channel is outside the right domain.**
    The left dark-channel rate is `0`, so the right-hand requirement `kr > 0`
    (right A2) fails.  The right rate-ratio theorem cannot be applied there;
    only the definitional zero-rate yield `0` is used.

    **相容性边界：暗通道在右定义域之外。** 左工件暗通道速率为 `0`，因此右工件
    要求 `kr > 0`（右 A2）失效。右工件的速率比定理不能用于此处；只使用定义性
    的零速率产率 `0`。 -/
theorem dark_channel_outside_right_domain (kappa : ℝ) (mu : Dipole) :
    darkRate kappa mu = 0 ∧ ¬ (0 < darkRate kappa mu) := by
  constructor
  · exact darkRate_eq_zero kappa mu
  · rw [darkRate_eq_zero]
    exact lt_irrefl (0 : ℝ)

/-- **Ideal-limit regime (`knr = 0`).**  With no nonradiative loss both the
    bright channel and the monomer reference have unit photon-counting quantum
    yield, while the dark channel remains at `0`.  Thus the factor-of-two
    bright rate enhancement is invisible to the ideal quantum yield but the
    bright/dark distinction survives.

    **理想极限区域（`knr = 0`）。** 无非辐射损失时，亮通道与单体参考的光子
    计数量子产率均为 `1`，暗通道仍为 `0`。因此因子二的亮通道速率增强对理想
    量子产率不可见，但亮/暗区分仍然保留。 -/
theorem ideal_limit {N0 kappa : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa)
    (hμ : 0 < FRENKEL2.dipoleNormSq mu) :
    brightYield N0 kappa 0 mu = 1 ∧
    monomerYield N0 kappa 0 mu = 1 ∧
    darkYield N0 kappa 0 mu = 0 := by
  obtain ⟨hb, hm⟩ := yields_ideal hN0 hκ hμ
  exact ⟨hb, hm,
    darkYield_eq_zero (N0 := N0) (kappa := kappa) (mu := mu) (knr := 0)⟩

/-- **Observational distinguishability of bright and dark channels.**  For
    every `knr ≥ 0` the dark yield `0` is strictly below the positive bright
    yield.

    **亮/暗通道的观测可区分性。** 对任意 `knr ≥ 0`，暗通道产率 `0` 严格小于
    正的亮通道产率。 -/
theorem bright_dark_distinguishable {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa)
    (hμ : 0 < FRENKEL2.dipoleNormSq mu) (hknr : 0 ≤ knr) :
    darkYield N0 kappa knr mu < brightYield N0 kappa knr mu := by
  rw [darkYield_eq_zero (kappa := kappa) (mu := mu) (knr := knr)]
  exact brightYield_pos hN0 hκ hμ hknr

/-- **Strict monomer/bright distinguishability for `knr > 0`.**  The
    factor-of-two radiative enhancement is observable in the yield exactly
    when there is a positive nonradiative loss channel.

    **`knr > 0` 时单体/亮通道的严格可区分性。** 因子二的辐射增强恰好在存在正
    非辐射损失通道时可在产率中观测。 -/
theorem monomer_bright_distinguishable {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa)
    (hμ : 0 < FRENKEL2.dipoleNormSq mu) (hknr : 0 ≤ knr) (hknrpos : 0 < knr) :
    monomerYield N0 kappa knr mu < brightYield N0 kappa knr mu :=
  monomerYield_lt_brightYield_of_pos hN0 hκ hμ hknr hknrpos

namespace Witness

/-- The concrete witness dipole `(1,0,0)` has positive squared norm `1`. -/
lemma witness_dipole_pos :
    0 < FRENKEL2.dipoleNormSq FRENKEL2.witnessDipole := by
  rw [FRENKEL2.witnessDipole_normSq]
  norm_num

/-- Witness rates at `kappa = 1` and `mu = (1,0,0)`: bright `2`, monomer `1`,
    dark `0`. -/
lemma witness_rates :
    brightRate 1 FRENKEL2.witnessDipole = 2 ∧
    monomerRef 1 FRENKEL2.witnessDipole = 1 ∧
    darkRate 1 FRENKEL2.witnessDipole = 0 := by
  constructor
  · rw [brightRate_eq_twice_monomer]
    unfold monomerRef FRENKEL2.monomerRate
    rw [FRENKEL2.witnessDipole_normSq]
    norm_num
  constructor
  · unfold monomerRef FRENKEL2.monomerRate
    rw [FRENKEL2.witnessDipole_normSq]
    norm_num
  · exact darkRate_eq_zero 1 FRENKEL2.witnessDipole

/-- Witness yields at `kappa = 1`, `knr = 1`, `N0 = 1`: bright `2/3`,
    monomer `1/2`, dark `0`. -/
lemma witness_yields :
    brightYield 1 1 1 FRENKEL2.witnessDipole = 2 / 3 ∧
    monomerYield 1 1 1 FRENKEL2.witnessDipole = 1 / 2 ∧
    darkYield 1 1 1 FRENKEL2.witnessDipole = 0 := by
  have hrates := witness_rates
  constructor
  · unfold brightYield
    rw [hrates.1]
    rw [PHOTONQY.quantumYield_eq_rateRatio (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  constructor
  · unfold monomerYield
    rw [hrates.2.1]
    rw [PHOTONQY.quantumYield_eq_rateRatio (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · unfold darkYield
    rw [hrates.2.2]
    exact quantumYield_zero_rate 1 1

/-- **Non-empty concrete witness.**  Take `kappa = 1`, `mu = (1,0,0)`,
    `knr = 1`, `N0 = 1`.  The bright rate is `2`, the monomer reference rate
    is `1`, the dark rate is `0`; the bright yield is `2/3`, the monomer yield
    is `1/2`, the dark yield is `0`, and the monomer yield is strictly smaller
    than the bright yield.

    **非空具体见证。** 取 `kappa = 1`、`mu = (1,0,0)`、`knr = 1`、`N0 = 1`。
    亮通道速率为 `2`、单体参考速率为 `1`、暗通道速率为 `0`；亮通道产率为
    `2/3`、单体产率为 `1/2`、暗通道产率为 `0`，且单体产率严格小于亮通道
    产率。 -/
theorem witness_Result :
    brightRate 1 FRENKEL2.witnessDipole = 2 ∧
    monomerRef 1 FRENKEL2.witnessDipole = 1 ∧
    darkRate 1 FRENKEL2.witnessDipole = 0 ∧
    brightYield 1 1 1 FRENKEL2.witnessDipole = 2 / 3 ∧
    monomerYield 1 1 1 FRENKEL2.witnessDipole = 1 / 2 ∧
    darkYield 1 1 1 FRENKEL2.witnessDipole = 0 ∧
    monomerYield 1 1 1 FRENKEL2.witnessDipole <
      brightYield 1 1 1 FRENKEL2.witnessDipole := by
  obtain ⟨hb, hm, hd⟩ := witness_rates
  obtain ⟨hyb, hym, hyd⟩ := witness_yields
  refine ⟨hb, hm, hd, hyb, hym, hyd, ?_⟩
  rw [hym, hyb]
  norm_num

/-- **Direct instance of the main theorem.**  Calling `ChemRelation.Result` at
    the witness data (`kappa = 1`, `mu = (1,0,0)`, `N0 = 1`, `knr = 1`) and
    extracting the strict-yield branch shows that the main theorem is
    non-vacuous.

    **主定理的直接实例。** 在见证数据（`kappa = 1`、`mu = (1,0,0)`、
    `N0 = 1`、`knr = 1`）上调用 `ChemRelation.Result` 并取出严格产率分支，
    说明主定理非空。 -/
theorem witness_Result_instance :
    monomerYield 1 1 1 FRENKEL2.witnessDipole <
      brightYield 1 1 1 FRENKEL2.witnessDipole := by
  have h := Result (kappa := 1) (mu := FRENKEL2.witnessDipole)
    (N0 := 1) (knr := 1) (by norm_num) witness_dipole_pos
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
  exact h.2.2.1.2.1 (by norm_num : (0 : ℝ) < 1)

/-- **Ideal-limit witness.**  At the same data with `knr = 0`, both the bright
    and the monomer-reference yields are `1`, while the dark yield is `0`.

    **理想极限见证。** 同一数据取 `knr = 0` 时，亮通道与单体参考产率均为 `1`，
    暗通道产率为 `0`。 -/
theorem witness_ideal_limit :
    brightYield 1 1 0 FRENKEL2.witnessDipole = 1 ∧
    monomerYield 1 1 0 FRENKEL2.witnessDipole = 1 ∧
    darkYield 1 1 0 FRENKEL2.witnessDipole = 0 := by
  have h := ideal_limit (N0 := 1) (kappa := 1) (mu := FRENKEL2.witnessDipole)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) witness_dipole_pos
  exact h

/-- **Antiparallel witness.**  At the same data, the antiparallel bright rate
    is `2`, the antiparallel dark rate is `0`, the antiparallel bright yield
    is `2/3`, and the antiparallel dark yield is `0`.

    **反平行见证。** 同一数据下，反平行亮速率为 `2`、反平行暗速率为 `0`、
    反平行亮产率为 `2/3`、反平行暗产率为 `0`。 -/
theorem witness_antiparallel :
    antiBrightRate 1 FRENKEL2.witnessDipole = 2 ∧
    antiDarkRate 1 FRENKEL2.witnessDipole = 0 ∧
    antiBrightYield 1 1 1 FRENKEL2.witnessDipole = 2 / 3 ∧
    antiDarkYield 1 1 1 FRENKEL2.witnessDipole = 0 := by
  have h := witness_rates
  have hy := witness_yields
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [antiBrightRate_eq_twice_monomer, h.2.1]
    norm_num
  · exact antiDarkRate_eq_zero 1 FRENKEL2.witnessDipole
  · rw [antiBrightYield_eq_brightYield, hy.1]
  · rw [antiDarkYield_eq_darkYield, hy.2.2]

end Witness

end

end ChemRelation
