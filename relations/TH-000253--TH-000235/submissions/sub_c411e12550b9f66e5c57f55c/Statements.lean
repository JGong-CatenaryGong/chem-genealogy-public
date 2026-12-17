import Proofs.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 关系主声明与非空见证 / Main relation statement and nonempty witnesses

【中文】本文件在候选空间（线性扫描实现中的二态 Landau–Zener 交叉与紧致约束域
`D`）内证明主声明 `ChemRelation.Result`。

右端 TH-000235 的 `CISEAM.gap`、`CISEAM.seam`、
`CISEAM.seam_eq_zeroSet`、`CISEAM.exists_pos_gap_of_seam_disjoint` 被实例化到
`Q=ℝ`、`a(q)=αq/2`、`b(q)=V`、`d(q)=-αq/2`、交叉点 `q=0`。左端 TH-000253 的
`AIEDYN.gammaOf`、`AIEDYN.funnelHazard`、`AIEDYN.funnelHazard_pos` 与
`AIEDYN.hazard_agg_lt_sol` 通过桥
`ChemRelation.gammaOf_eq_gap_formula` 与
`ChemRelation.funnelHazard_eq_gap_formula` 接入。

主结论包含：
* 右端 CI 缝为空，右端能隙在紧致域 `D` 上有统一严格正下界 `ε`，且 `ε ≤ 2|V|`；
  右端“可达零能隙”分支被排除；
* 左端 LZ 指数等于 `π ΔE(0)²/(2ħ|α|)`，漏斗风险率等于
  `ν(1-exp(-(π ΔE(0)²/(2ħ|α|))))` 且严格为正；
* 固定 `γ` 时左端风险率随尝试速率严格递增。

`ChemRelation.witness_Result` 给出非空具体见证；`ChemRelation.witness_log_two_Result`
给出 `γ=log 2`、每次尝试通过概率 `1/2`、`ν=2` 时风险率恰为 `1` 的见证；
`ChemRelation.bridge_failure_distinguishable` 记录去掉 `V≠0` 桥前提后两侧的可区分性。

[English] This file proves the main declaration `ChemRelation.Result` inside the candidate
space (a two-state Landau–Zener crossing realized as a linear sweep with a compact confined
domain `D`).

The right TH-000235 declarations `CISEAM.gap`, `CISEAM.seam`,
`CISEAM.seam_eq_zeroSet`, and `CISEAM.exists_pos_gap_of_seam_disjoint` are instantiated at
`Q=ℝ`, `a(q)=αq/2`, `b(q)=V`, `d(q)=-αq/2`, with crossing `q=0`. The left TH-000253
declarations `AIEDYN.gammaOf`, `AIEDYN.funnelHazard`, `AIEDYN.funnelHazard_pos`, and
`AIEDYN.hazard_agg_lt_sol` enter through the bridge
`ChemRelation.gammaOf_eq_gap_formula` and `ChemRelation.funnelHazard_eq_gap_formula`.

The main conclusion includes:
* the right CI seam is empty, the right gap has a uniform strictly positive lower bound `ε`
  on the compact domain `D`, with `ε ≤ 2|V|`; the right accessible-zero-gap branch is
  excluded;
* the left LZ exponent equals `π ΔE(0)²/(2ħ|α|)`, and the funnel hazard equals
  `ν(1-exp(-(π ΔE(0)²/(2ħ|α|))))` and is strictly positive;
* at fixed `γ` the left hazard is strictly increasing in the attempt rate.

`ChemRelation.witness_Result` gives a nonempty concrete witness;
`ChemRelation.witness_log_two_Result` gives the witness `γ=log 2`, per-attempt passage
probability `1/2`, and hazard exactly `1` at `ν=2`;
`ChemRelation.bridge_failure_distinguishable` records the distinguishability of the two
sides when the bridge premise `V≠0` is dropped.
-/

noncomputable section

namespace ChemRelation

open Real

/-- 主声明：线性扫描实现中右端 CI 缝/能隙结果与左端 LZ 漏斗结果的显式条件组合。
    
    Main statement: explicit conditional composition of the right endpoint's seam/gap
    results with the left endpoint's LZ funnel results in the linear-sweep realization. -/
theorem Result :
    ∀ {V hbar alpha nu : ℝ} {D : Set ℝ},
      LinearSweepBridge V hbar alpha nu →
      IsCompact D → (0 : ℝ) ∈ D →
        (sweepSeam V alpha = ∅ ∧
         (∀ q ∈ D,
           0 < CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q) ∧
         (∃ ε > 0,
           (∀ q ∈ D,
             ε ≤ CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q) ∧
           ε ≤ 2 * |V| ∧
           nu * (1 - Real.exp
             (-(Real.pi * ε ^ 2 / (2 * hbar * |alpha|)))) ≤
             AIEDYN.funnelHazard nu (AIEDYN.gammaOf V hbar alpha)) ∧
         (¬ ∃ q ∈ D,
           CISEAM.gap (sweepA alpha) (sweepB V) (sweepD alpha) q = 0) ∧
         crossingGap V alpha = 2 * |V|) ∧
        (AIEDYN.gammaOf V hbar alpha =
          lzExponentOfGap hbar alpha (crossingGap V alpha) ∧
         0 < AIEDYN.gammaOf V hbar alpha ∧
         AIEDYN.funnelHazard nu (AIEDYN.gammaOf V hbar alpha) =
           funnelHazardOfGap nu hbar alpha (crossingGap V alpha) ∧
         0 < AIEDYN.funnelHazard nu (AIEDYN.gammaOf V hbar alpha)) ∧
        (∀ {nuAgg nuSol : ℝ}, 0 < nuAgg → nuAgg < nuSol →
          AIEDYN.funnelHazard nuAgg (AIEDYN.gammaOf V hbar alpha) <
            AIEDYN.funnelHazard nuSol (AIEDYN.gammaOf V hbar alpha)) := by
  intro V hbar alpha nu D hbridge hcompact hzero
  rcases hbridge with ⟨hV, hhbar, halpha, hnu⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨sweepSeam_eq_empty V alpha hV, ?_, ?_, ?_,
      crossingGap_eq_two_abs V alpha⟩
    · intro q _hq
      exact gap_pos_of_bridge V alpha q hV
    · exact exists_uniform_gap_and_hazard_lower_bound
        V hbar alpha nu hV hhbar halpha hnu hcompact hzero
    · exact no_zero_gap_on_domain V alpha hV D
  · refine ⟨gammaOf_eq_gap_formula V hbar alpha hhbar halpha,
      AIEDYN.gammaOf_pos hV hhbar halpha,
      funnelHazard_eq_gap_formula V hbar alpha nu hhbar halpha,
      funnelHazard_pos_of_bridge V hbar alpha nu hV hhbar halpha hnu⟩
  · intro nuAgg nuSol hnuAgg hlt
    exact hazard_order_of_bridge V hbar alpha hV hhbar halpha hnuAgg hlt

/-- 简单具体见证：`V=1`、`ħ=1`、`α=1`、`ν=2`，紧致域 `[0,1]` 含交叉点 `0`。
    此时 `ΔE(0)=2`、`γ=2π`、风险率 `2(1-exp(-2π))>0`。
    Simple concrete witness: `V=1`, `ħ=1`, `α=1`, `ν=2`, compact domain `[0,1]`
    containing the crossing `0`. Here `ΔE(0)=2`, `γ=2π`, and the hazard
    `2(1-exp(-2π))` is positive. -/
theorem witness_bridge : LinearSweepBridge 1 1 1 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem witness_Result :
    LinearSweepBridge 1 1 1 2 ∧
    IsCompact (Set.Icc (0 : ℝ) 1) ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    crossingGap 1 1 = 2 ∧
    AIEDYN.gammaOf 1 1 1 = 2 * Real.pi ∧
    AIEDYN.funnelHazard 2 (AIEDYN.gammaOf 1 1 1) =
      2 * (1 - Real.exp (-(2 * Real.pi))) := by
  have hgamma : AIEDYN.gammaOf 1 1 1 = 2 * Real.pi := by
    unfold AIEDYN.gammaOf
    norm_num
  refine ⟨witness_bridge, ?_, ?_, ?_, hgamma, ?_⟩
  · exact isCompact_Icc
  · norm_num
  · rw [crossingGap_eq_two_abs]
    norm_num
  · rw [AIEDYN.funnelHazard_eq_exp, hgamma]

/-- `γ=log 2` 的精确见证：取 `V=√(log 2/(2π))`、`ħ=1`、`α=1`、`ν=2`。
    此时左端每次尝试通过概率为 `1/2`，风险率为 `1`。
    Exact `γ=log 2` witness: take `V=√(log 2/(2π))`, `ħ=1`, `α=1`, `ν=2`.
    The left per-attempt passage probability is `1/2` and the hazard is `1`. -/
def witnessV : ℝ := Real.sqrt (Real.log 2 / (2 * Real.pi))

theorem witnessV_pos : 0 < witnessV := by
  unfold witnessV
  apply Real.sqrt_pos_of_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < 2 * Real.pi := by positivity
  exact div_pos hlog hpi

theorem witnessV_ne_zero : witnessV ≠ 0 := ne_of_gt witnessV_pos

theorem witnessV_sq : witnessV ^ 2 = Real.log 2 / (2 * Real.pi) := by
  unfold witnessV
  rw [Real.sq_sqrt]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < 2 * Real.pi := by positivity
  exact le_of_lt (div_pos hlog hpi)

theorem gammaOf_witnessV : AIEDYN.gammaOf witnessV 1 1 = Real.log 2 := by
  unfold AIEDYN.gammaOf
  rw [witnessV_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

theorem witness_log_two_Result :
    LinearSweepBridge witnessV 1 1 2 ∧
    crossingGap witnessV 1 = 2 * |witnessV| ∧
    AIEDYN.gammaOf witnessV 1 1 = Real.log 2 ∧
    AIEDYN.passageProb (AIEDYN.gammaOf witnessV 1 1) = (1 : ℝ) / 2 ∧
    AIEDYN.funnelHazard 2 (AIEDYN.gammaOf witnessV 1 1) = 1 := by
  refine ⟨?_, ?_, gammaOf_witnessV, ?_, ?_⟩
  · refine ⟨witnessV_ne_zero, by norm_num, by norm_num, by norm_num⟩
  · exact crossingGap_eq_two_abs witnessV 1
  · rw [gammaOf_witnessV]
    exact AIEDYN.passageProb_log_two
  · rw [gammaOf_witnessV]
    exact AIEDYN.funnelHazard_two_log_two

/-- 桥前提失效的可区分性：去掉 `V≠0` 后，`V=0` 使右端 CI 缝含交叉点
`0`（零能隙分支），同时左端 `γ=0`、每次尝试通过概率为 `0`、风险率为 `0`。
因此若读者不接受 `V≠0`，两侧结论分别落入右端零能隙分支和左端零风险率点，
不再给出正的 LZ 指数与正风险率；这不是“无关”，而是显式桥前提的必要性。
    Distinguishability when a bridge premise fails: dropping `V≠0` and taking `V=0`
    makes the right CI seam contain the crossing `0` (zero-gap branch), while on the left
    `γ=0`, the per-attempt passage probability is `0`, and the hazard is `0`. Thus without
    `V≠0` the two sides fall into the right zero-gap branch and the left zero-hazard point
    and no longer give a positive LZ exponent or positive hazard; this shows the necessity
    of the explicit bridge premise, not irrelevance. -/
theorem bridge_failure_distinguishable :
    (0 : ℝ) ∈ sweepSeam 0 1 ∧
    crossingGap 0 1 = 0 ∧
    AIEDYN.gammaOf 0 1 1 = 0 ∧
    AIEDYN.passageProb (AIEDYN.gammaOf 0 1 1) = 0 ∧
    AIEDYN.funnelHazard 2 (AIEDYN.gammaOf 0 1 1) = 0 := by
  have hgamma : AIEDYN.gammaOf 0 1 1 = 0 := by
    unfold AIEDYN.gammaOf
    norm_num
  refine ⟨?_, ?_, hgamma, ?_, ?_⟩
  · simp [sweepSeam, CISEAM.seam, sweepA, sweepB, sweepD]
  · rw [crossingGap_eq_two_abs]
    norm_num
  · rw [hgamma]
    unfold AIEDYN.passageProb AIEDYN.pdia
    norm_num
  · rw [hgamma, AIEDYN.funnelHazard_eq_exp]
    norm_num

end ChemRelation

end
