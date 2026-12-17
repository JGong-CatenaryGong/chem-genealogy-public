import Proofs.Bridge
import Mathlib.Tactic.NormNum

/-!
# 关系主声明、具体见证与排除边界 / Main statement, witnesses and boundaries

【中文】主声明 `ChemRelation.Result` 覆盖左端简并与非简并两支：在显式桥
`ChemRelation.ExcimerPhotonCountingBridge kD kDr photonYield` 下，延迟激基缔合物的理想全时
积分光子数等于 `N0 * PHOTONQY.quantumYield N0 kfM kM`。右端量子产率在此只承担初始单体形成
分支的概率解释。具体见证使用右端原有数值见证 `(N0,kr,knr)=(2,3,5)`，映射为左端
`(N0,kM,kfM,kD,kDr,photonYield)=(2,5,3,1,1,1)`，两侧均给出 `3/4` 个光子（量子产率为 `3/8`）。

边界引理表明：若辐射损失只是总损失的一部分，计数严格按 `kDr/kD` 缩放；并且任何具有正初值
的右端瞬时发光轨迹都不可能等于左端从零开始的延迟激基缔合物轨迹。因此本结果不是模型内等价
或轨迹观测等价。

[English] The main declaration `ChemRelation.Result` covers both left branches. Under the explicit
photon-counting bridge, the ideal complete-time delayed-excimer photon count equals
`N0 * PHOTONQY.quantumYield N0 kfM kM`; the right yield is interpreted only as the initial monomer's
formation branching probability. A concrete witness maps the right endpoint's own `(2,3,5)` example
to left parameters `(2,5,3,1,1,1)` and gives `3/4` photons (yield `3/8`). Boundary lemmas show exact
`kDr/kD` scaling when the all-radiative bridge fails and prove that no positive-initial-value right
prompt trajectory can equal the left zero-initial-value delayed trajectory. Hence this is not model
or trajectory observational equivalence.
-/

noncomputable section

namespace ChemRelation

/-- Main result: the complete-time delayed-excimer photon count is the initial population times the
    right single-state yield after mapping `kr = kfM` and `knr = kM`, provided all excimer loss is
    radiative and each event contributes one collected photon. Both `Γ = kD` and `Γ ≠ kD` are covered. -/
theorem Result (N0 kM kfM kD kDr photonYield : ℝ)
    (hN0 : 0 < N0) (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD)
    (_hkDr : 0 ≤ kDr) (hBridge : ExcimerPhotonCountingBridge kD kDr photonYield) :
    excimerPhotonCount N0 kM kfM kD kDr photonYield =
      N0 * PHOTONQY.quantumYield N0 kfM kM := by
  rcases hBridge with ⟨_hDrPos, _hDrLe, hDrEq, hYieldEq⟩
  rw [excimerPhotonCount_eq_branching_fraction N0 kM kfM kD kDr photonYield
    hkM hkf hkD _hkDr]
  rw [hYieldEq, one_mul, hDrEq, div_self (ne_of_gt hkD), one_mul]
  rw [PHOTONQY.quantumYield_eq_rateRatio hN0 hkf (le_of_lt hkM)]
  have hden : kM + kfM = kfM + kM := by ring
  unfold EXCIMERKIN.gamma
  rw [hden]
  ring

/-- Nonempty concrete witness, using the right endpoint's original numerical example. -/
theorem witness_Result :
    0 < (2 : ℝ) ∧ 0 < (5 : ℝ) ∧ 0 < (3 : ℝ) ∧ 0 < (1 : ℝ) ∧
    0 ≤ (1 : ℝ) ∧ ExcimerPhotonCountingBridge 1 1 1 ∧
    excimerPhotonCount 2 5 3 1 1 1 = 3 / 4 ∧
    PHOTONQY.quantumYield 2 3 5 = 3 / 8 := by
  have hBridge : ExcimerPhotonCountingBridge 1 1 1 := by
    norm_num [ExcimerPhotonCountingBridge]
  have h := Result 2 5 3 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hBridge
  have hQY : PHOTONQY.quantumYield 2 3 5 = 3 / 8 :=
    PHOTONQY.witness_parameters.2.2.2
  rw [hQY] at h
  norm_num at h
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hBridge, h, hQY⟩

/-- Nonempty degenerate witness: `Γ = 2 = kD`, with photon count `1/2`. -/
theorem witness_Result_degenerate :
    0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧
    0 ≤ (2 : ℝ) ∧ ExcimerPhotonCountingBridge 2 2 1 ∧
    EXCIMERKIN.gamma 1 1 = 2 ∧
    excimerPhotonCount 1 1 1 2 2 1 = 1 / 2 ∧
    PHOTONQY.quantumYield 1 1 1 = 1 / 2 := by
  have hBridge : ExcimerPhotonCountingBridge 2 2 1 := by
    norm_num [ExcimerPhotonCountingBridge]
  have h := Result 1 1 1 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hBridge
  have hQY : PHOTONQY.quantumYield 1 1 1 = 1 / 2 := by
    rw [PHOTONQY.quantumYield_eq_rateRatio (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hQY] at h
  norm_num at h
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hBridge, by norm_num [EXCIMERKIN.gamma], h, hQY⟩

/-- Failure of the all-radiative bridge is quantitatively distinguishable: with total loss `3` but
    radiative loss `1`, the count is `1/6`, whereas all-radiative loss gives `1/2`. -/
theorem witness_bridge_failure_distinguishable :
    excimerPhotonCount 1 1 1 3 1 1 = 1 / 6 ∧
    excimerPhotonCount 1 1 1 3 3 1 = 1 / 2 ∧
    (1 / 6 : ℝ) ≠ 1 / 2 := by
  have hPartial := excimerPhotonCount_eq_branching_fraction 1 1 1 3 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hBridge : ExcimerPhotonCountingBridge 3 3 1 := by
    norm_num [ExcimerPhotonCountingBridge]
  have hFull := Result 1 1 1 3 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hBridge
  have hQY : PHOTONQY.quantumYield 1 1 1 = 1 / 2 := by
    rw [PHOTONQY.quantumYield_eq_rateRatio (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hQY] at hFull
  norm_num [EXCIMERKIN.gamma] at hPartial hFull
  exact ⟨hPartial, hFull, by norm_num⟩

/-- The delayed excimer population is not a right prompt-emitting population: it starts at zero,
    while every admissible right prompt trajectory starts at a strictly positive population. -/
theorem excimer_not_prompt_population (N0 kM kfM kD : ℝ) :
    ¬ ∃ M kr knr : ℝ, 0 < M ∧ 0 < kr ∧ 0 ≤ knr ∧
      (∀ t : ℝ, 0 ≤ t →
        excimerBranchPopulation N0 kM kfM kD t = PHOTONQY.population M kr knr t) := by
  rintro ⟨M, kr, knr, hM, _hkr, _hknr, htraj⟩
  have h0 := htraj 0 (le_refl 0)
  have hLeft : excimerBranchPopulation N0 kM kfM kD 0 = 0 := by
    by_cases hdeg : EXCIMERKIN.gamma kM kfM = kD
    · simp [excimerBranchPopulation, hdeg, EXCIMERKIN.excimerPopulationDeg]
    · simp [excimerBranchPopulation, hdeg, EXCIMERKIN.excimerPopulationNondeg]
  have hRight : PHOTONQY.population M kr knr 0 = M := PHOTONQY.population_zero M kr knr
  rw [hLeft, hRight] at h0
  linarith

end ChemRelation

end
