/-
  Main declaration for the relation between TH-000253 (AIEDYN) and
  TH-000010 (RACI).

  The result proved here is a **conditional composition** in an explicit
  candidate space.  The candidate space consists of:

  * an AIEDYN homogeneous-Poisson independent-attempt funnel scenario:
    `γ > 0`, `0 < ν_agg < ν_sol` (common Landau–Zener exponent, strictly
    smaller aggregate attempt rate);
  * a RACI shared parameter tuple `k_r, A_nr, k_B, T > 0` (a single shared
    tuple for the two states, as required by RACI A2);
  * the explicit bridge `B : RateBridge γ ν_sol ν_agg A_nr B_sol B_agg k_r k_B T`
    identifying the RACI nonradiative rate with the AIEDYN effective funnel
    hazard at both states (BP1).

  Under the bridge:

  1. AIEDYN's theorem `AIEDYN.hazard_agg_lt_sol` gives
     `k_f,agg < k_f,sol`.
  2. The two rate identifications turn this into
     `k_nr(B_agg) < k_nr(B_sol)`.
  3. RACI's bidirectional criterion `RACI.nonradiativeRate_lt_iff` derives the
     strict barrier increase `B_sol < B_agg` (this is not an extra hypothesis
     of `Result`; it is generated from the left aggregation inequality under
     the bridge).
  4. RACI's main theorem `RACI.raci_mechanism` then gives the strict increase
     of the quantum yield; the yield criterion `RACI.quantumYield_lt_iff`
     gives the equivalence between yield increase and hazard decrease.

  The result is conditional on the rate bridge.  It is not an unconditional
  implication or equivalence of the two full theories: AIEDYN contains
  Poisson-attempt, survival, and mean-first-passage content that RACI does not,
  and RACI contains the radiative channel and quantum yield that AIEDYN does
  not.  The right-hand barrier gap is *derived* here, but only because the
  bridge equates the two rates at the two states.

  本文件给出 TH-000253（AIEDYN）与 TH-000010（RACI）关系的主声明。此处证明
  显式候选空间内的**条件组合**：候选空间由左侧聚集情形（公共 `γ > 0`、
  `0 < ν_agg < ν_sol`）、右侧共享正参数组 `k_r, A_nr, k_B, T > 0`、以及显式
  速率桥 `RateBridge`（在两物态上把 RACI 非辐射速率识别为 AIEDYN 有效漏斗
  风险率）组成。桥下：(1) 左侧定理给出 `k_f,agg < k_f,sol`；(2) 两条速率
  识别给出 `k_nr(Bagg) < k_nr(Bsol)`；(3) 右侧双向判据推出 `Bsol < Bagg`
  （它不是 `Result` 的额外假设，而是由左侧聚集不等式在桥下生成）；(4) 右侧
  主定理 `RACI.raci_mechanism` 给出量子产额严格上升，`RACI.quantumYield_lt_iff`
  给出产额上升与风险率下降的等价。结论以速率桥为条件；不是两完整理论间的
  无条件蕴含或等价：AIEDYN 的 Poisson 尝试、生存函数、平均首次通过时间在
  RACI 中没有对应物，RACI 的辐射通道与量子产额在 AIEDYN 中也没有对应物。
  右侧势垒差在此是由桥与左侧不等式推出的，而非独立假设。
-/
import Proofs

noncomputable section

namespace ChemRelation

/-- The bundled conclusions of `ChemRelation.Result`.  Every field is a
proposition, so the structure lives in `Prop` and can be the return type of a
theorem.

  `ChemRelation.Result` 的打包结论；所有字段都是命题，故结构位于 `Prop`，
  可作为定理的返回类型。 -/
structure CompositionResult (γ νsol νagg Anr Bsol Bagg kr kB T : ℝ)
    (B : RateBridge γ νsol νagg Anr Bsol Bagg kr kB T) : Prop where
  /-- AIEDYN's strict decrease of the effective funnel hazard from solution to
  aggregate at common `γ` and `0 < ν_agg < ν_sol`. -/
  left_hazard_lt :
    AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ
  /-- Strict decrease of the RACI nonradiative rate, derived from the bridge and
  the left inequality. -/
  right_rate_lt :
    RACI.nonradiativeRate Anr Bagg kB T <
      RACI.nonradiativeRate Anr Bsol kB T
  /-- Strict increase of the RACI access barrier, derived from the rate
  inequality via `RACI.nonradiativeRate_lt_iff`, not assumed. -/
  barrier_lt : Bsol < Bagg
  /-- Solution-state rate identification (the first bridge field). -/
  rate_sol_eq :
    RACI.nonradiativeRate Anr Bsol kB T = AIEDYN.funnelHazard νsol γ
  /-- Aggregate-state rate identification (the second bridge field). -/
  rate_agg_eq :
    RACI.nonradiativeRate Anr Bagg kB T = AIEDYN.funnelHazard νagg γ
  /-- Strict increase of the RACI quantum yield, expressed with the left-hand
  hazards via the bridge. -/
  yield_strict :
    RACI.quantumYield kr (AIEDYN.funnelHazard νsol γ) <
      RACI.quantumYield kr (AIEDYN.funnelHazard νagg γ)
  /-- The RACI yield criterion applied to the two left-hand hazards:
  `Φ_agg > Φ_sol ↔ k_f,agg < k_f,sol` at fixed positive `k_r`. -/
  yield_iff_hazard :
    (RACI.quantumYield kr (AIEDYN.funnelHazard νsol γ) <
        RACI.quantumYield kr (AIEDYN.funnelHazard νagg γ)) ↔
      AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ
  /-- Equivalence of the two aggregation criteria under the rate bridge:
  `ν_agg < ν_sol ↔ B_sol < B_agg`. -/
  criterion_equiv : (νagg < νsol) ↔ (Bsol < Bagg)

/-- **Primary declaration: conditional composition of AIEDYN (TH-000253) and
RACI (TH-000010) under the explicit rate bridge.**

Let `γ > 0`, `0 < ν_agg < ν_sol`, and let `B : RateBridge` identify the RACI
nonradiative rates at the shared positive parameters with the AIEDYN effective
funnel hazards at the two attempt rates.  Then:

* `k_f,agg < k_f,sol` (AIEDYN);
* `k_nr(B_agg) < k_nr(B_sol)` and `B_sol < B_agg` (RACI rate and barrier
  criteria, the latter derived);
* `Φ_agg > Φ_sol` with the left-hand hazards;
* `Φ_agg > Φ_sol ↔ k_f,agg < k_f,sol` and `ν_agg < ν_sol ↔ B_sol < B_agg`.

The strict barrier gap is not assumed: it follows from the left inequality and
the rate identification.  The result is nevertheless conditional on the rate
bridge; without it the two theories describe different rates and neither
implies the other's conclusions.

  **主声明：速率桥下 AIEDYN（TH-000253）与 RACI（TH-000010）的条件组合。**
  设 `γ > 0`、`0 < ν_agg < ν_sol`，桥 `B` 在两物态上把共享正参数下的 RACI
  非辐射速率识别为 AIEDYN 有效漏斗风险率。则 `k_f,agg < k_f,sol`；
  `k_nr(Bagg) < k_nr(Bsol)` 且 `Bsol < Bagg`（右侧速率与势垒判据，后者由前者
  推出）；用量子产额写为 `Φ_agg > Φ_sol`；并且 `Φ_agg > Φ_sol ↔
  k_f,agg < k_f,sol` 与 `ν_agg < ν_sol ↔ Bsol < Bagg`。严格势垒差不是假设，
  而由左侧不等式与速率识别推出。结论仍以速率桥为条件；无桥时两理论描述不同
  速率，互不蕴含对方结论。 -/
theorem Result {γ νsol νagg Anr Bsol Bagg kr kB T : ℝ}
    (hγ : 0 < γ) (hνagg : 0 < νagg) (hlt : νagg < νsol)
    (B : RateBridge γ νsol νagg Anr Bsol Bagg kr kB T) :
    CompositionResult γ νsol νagg Anr Bsol Bagg kr kB T B := by
  have hleft :
      AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ :=
    AIEDYN.hazard_agg_lt_sol hγ hνagg hlt
  have hrate :
      RACI.nonradiativeRate Anr Bagg kB T <
        RACI.nonradiativeRate Anr Bsol kB T := by
    calc
      RACI.nonradiativeRate Anr Bagg kB T = AIEDYN.funnelHazard νagg γ :=
        B.rate_agg_eq
      _ < AIEDYN.funnelHazard νsol γ := hleft
      _ = RACI.nonradiativeRate Anr Bsol kB T := B.rate_sol_eq.symm
  have hbar : Bsol < Bagg :=
    (RACI.nonradiativeRate_lt_iff B.Anr_pos B.kB_pos B.T_pos).mp hrate
  have hRACI :=
    RACI.raci_mechanism kr Anr kB T Bsol Bagg
      B.kr_pos B.Anr_pos B.kB_pos B.T_pos hbar
  have hyield :
      RACI.quantumYield kr (AIEDYN.funnelHazard νsol γ) <
        RACI.quantumYield kr (AIEDYN.funnelHazard νagg γ) := by
    have hy := hRACI.2
    rw [B.rate_sol_eq, B.rate_agg_eq] at hy
    exact hy
  have hyiff :
      (RACI.quantumYield kr (AIEDYN.funnelHazard νsol γ) <
          RACI.quantumYield kr (AIEDYN.funnelHazard νagg γ)) ↔
        AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ := by
    have hposagg : 0 < AIEDYN.funnelHazard νagg γ :=
      AIEDYN.funnelHazard_pos hνagg hγ
    have hpossol : 0 < AIEDYN.funnelHazard νsol γ :=
      AIEDYN.funnelHazard_pos (lt_trans hνagg hlt) hγ
    exact RACI.quantumYield_lt_iff B.kr_pos hposagg hpossol
  have hcrit : (νagg < νsol) ↔ (Bsol < Bagg) :=
    criterion_iff hγ hνagg B
  exact
    { left_hazard_lt := hleft
      right_rate_lt := hrate
      barrier_lt := hbar
      rate_sol_eq := B.rate_sol_eq
      rate_agg_eq := B.rate_agg_eq
      yield_strict := hyield
      yield_iff_hazard := hyiff
      criterion_equiv := hcrit }

namespace Witness

/-- `exp (-log 2) = 1/2`, used for the concrete RACI rate at barrier `log 2`. -/
lemma exp_neg_log_two : Real.exp (-(Real.log 2)) = (1 : ℝ) / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- `exp (-log 4) = 1/4`, used for the concrete RACI rate at barrier `log 4`. -/
lemma exp_neg_log_four : Real.exp (-(Real.log 4)) = (1 : ℝ) / 4 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- At `γ = log 2`, `k_B = T = 1`, the canonical solution barrier is `log 2`. -/
lemma canonicalBsol_log_two :
    canonicalBsol (Real.log 2) 1 1 = Real.log 2 := by
  unfold canonicalBsol
  rw [exp_neg_log_two]
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  norm_num
  rw [hlog]
  ring

/-- At `γ = log 2`, `ν_sol = 2`, `ν_agg = 1`, `k_B = T = 1`, the canonical
aggregate barrier is `log 4`. -/
lemma canonicalBagg_log_two :
    canonicalBagg (Real.log 2) 2 1 1 1 = Real.log 4 := by
  unfold canonicalBagg
  rw [canonicalBsol_log_two]
  have hlog : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  rw [hlog]

/-- With `A_nr = 2`, `k_B = T = 1`, the RACI rate at barrier `log 2` is `1`,
matching `AIEDYN.funnelHazard 2 (log 2)`. -/
lemma raci_rate_log_two_sol :
    RACI.nonradiativeRate 2 (Real.log 2) 1 1 = 1 := by
  unfold RACI.nonradiativeRate
  have h : -(Real.log 2 / (1 * 1)) = -(Real.log 2) := by
    field_simp
  rw [h, exp_neg_log_two]
  norm_num

/-- With `A_nr = 2`, `k_B = T = 1`, the RACI rate at barrier `log 4` is `1/2`,
matching `AIEDYN.funnelHazard 1 (log 2)`. -/
lemma raci_rate_log_four_agg :
    RACI.nonradiativeRate 2 (Real.log 4) 1 1 = (1 : ℝ) / 2 := by
  unfold RACI.nonradiativeRate
  have h : -(Real.log 4 / (1 * 1)) = -(Real.log 4) := by
    field_simp
  rw [h, exp_neg_log_four]
  norm_num

/-- Concrete rate bridge with `γ = log 2`, `ν_sol = 2`, `ν_agg = 1`,
`A_nr = 2`, `B_sol = log 2`, `B_agg = log 4`, `k_r = k_B = T = 1`.  Its barrier
values agree with the canonical construction at the witness parameters
(`canonicalBsol_log_two`, `canonicalBagg_log_two`).

  在 `γ = log 2`、`ν_sol = 2`、`ν_agg = 1`、`A_nr = 2`、`B_sol = log 2`、
  `B_agg = log 4`、`k_r = k_B = T = 1` 上的具体速率桥；其势垒数值与 `Proofs.lean` 典范桥在该见证参数处的取值一致
  （`canonicalBsol_log_two`、`canonicalBagg_log_two`）。 -/
theorem unitRateBridge :
    RateBridge (Real.log 2) 2 1 2 (Real.log 2) (Real.log 4) 1 1 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
   by rw [raci_rate_log_two_sol, AIEDYN.funnelHazard_two_log_two],
   by rw [raci_rate_log_four_agg, AIEDYN.funnelHazard_one_log_two]⟩


/-- **Non-empty concrete witness.**  The primary result instantiates at
`γ = log 2`, `ν_sol = 2`, `ν_agg = 1`, `A_nr = 2`, `B_sol = log 2`,
`B_agg = log 4`, and `k_r = k_B = T = 1`.  The conclusions become the concrete
strict inequalities

* `k_f(1, log 2) = 1/2 < 1 = k_f(2, log 2)`,
* `k_nr(2, log 4, 1, 1) = 1/2 < 1 = k_nr(2, log 2, 1, 1)`,
* `log 2 < log 4`,
* `Φ_sol = 1/2 < 2/3 = Φ_agg`.

Thus the bridge and the theorem's hypotheses are jointly satisfiable and the
conclusion is not vacuous.

  **非空具体见证。** 主结果在 `γ = log 2`、`ν_sol = 2`、`ν_agg = 1`、
  `A_nr = 2`、`B_sol = log 2`、`B_agg = log 4`、`k_r = k_B = T = 1` 处实例化，
  结论化为具体严格不等式 `k_f(1, log 2)=1/2<1=k_f(2, log 2)`、
  `k_nr(2, log 4, 1, 1)=1/2<1=k_nr(2, log 2, 1, 1)`、`log 2 < log 4` 以及
  `Φ_sol = 1/2 < 2/3 = Φ_agg`。故桥与定理假设可同时满足，结论非空泛。 -/
theorem witness_Result :
    AIEDYN.funnelHazard 1 (Real.log 2) <
      AIEDYN.funnelHazard 2 (Real.log 2) ∧
    RACI.nonradiativeRate 2 (Real.log 4) 1 1 <
      RACI.nonradiativeRate 2 (Real.log 2) 1 1 ∧
    Real.log 2 < Real.log 4 ∧
    RACI.quantumYield 1 (AIEDYN.funnelHazard 2 (Real.log 2)) <
      RACI.quantumYield 1 (AIEDYN.funnelHazard 1 (Real.log 2)) := by
  have hγ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hνagg : (0 : ℝ) < 1 := by norm_num
  have hlt : (1 : ℝ) < 2 := by norm_num
  have h :=
    Result (γ := Real.log 2) (νsol := 2) (νagg := 1) (Anr := 2)
      (Bsol := Real.log 2) (Bagg := Real.log 4) (kr := 1) (kB := 1) (T := 1)
      hγ hνagg hlt unitRateBridge
  exact ⟨h.left_hazard_lt, h.right_rate_lt, h.barrier_lt, h.yield_strict⟩

/-- The concrete witness yields are exactly `1/2` and `2/3`, so the strict
yield inequality of `witness_Result` is a genuine numerical comparison.

  具体见证的两条量子产额恰为 `1/2` 与 `2/3`，故 `witness_Result` 的严格产额
  不等式是真实数值比较。 -/
theorem witness_yield_values :
    RACI.quantumYield 1 (AIEDYN.funnelHazard 2 (Real.log 2)) = (1 : ℝ) / 2 ∧
    RACI.quantumYield 1 (AIEDYN.funnelHazard 1 (Real.log 2)) = (2 : ℝ) / 3 := by
  rw [AIEDYN.funnelHazard_two_log_two, AIEDYN.funnelHazard_one_log_two]
  constructor <;> norm_num [RACI.quantumYield]

end Witness

end ChemRelation

end
