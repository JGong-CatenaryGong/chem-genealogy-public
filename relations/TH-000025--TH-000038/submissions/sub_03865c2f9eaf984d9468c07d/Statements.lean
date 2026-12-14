/-
  ChemRelation — primary declaration, compatibility boundary, purely radiative
  regime and concrete witnesses for the relation between
  TH-000025 "Einstein A/B Coefficient Detailed-Balance Relation" v3 and
  TH-000038 "Stern–Volmer Quenching" v3.

  The endpoints are neither equivalent nor mutually implying: the left card
  fixes only the degeneracy-weighted ratio of the two Einstein B coefficients of
  a two-level transition (it explicitly introduces no kinetic model, no
  spontaneous-emission coefficient and no photochemical yield), while the right
  card fixes the Stern–Volmer law for purely dynamic quenching of a single
  fluorophore population (it introduces no Einstein coefficient and no
  degeneracy).  Inside the explicitly declared candidate space and under the
  explicit bridge premise `ChemRelation.bridgePremise` (same transition,
  radiative intrinsic channel, Einstein A/B conversion, positivity) the two
  interfaces are strictly composable:

  * the right intrinsic rate is decoded as `k0 = A21 + knr = C*B21 + knr`;
  * the Stern–Volmer constant becomes `K_SV = kq/(C*B21 + knr)`, and the right
    card's affine identity becomes `I0/I = 1 + (kq/(C*B21+knr))*q`;
  * the Einstein single-coefficient slope `kq/(C*B21)` is recovered **iff**
    `knr = 0` (the purely radiative branch);
  * in that branch, the emission-route slope equals the degeneracy-weighted
    $B_{12}$-route slope **iff** the left endpoint's detailed balance holds;
  * the quencher rate constant is recovered as `kq = K_SV*(C*B21 + knr)`.

  【中文】两端既不等价也互不蕴含：左端只固定两能级跃迁两个爱因斯坦 B 系数
  的带简并度权重之比（明确不引入动力学模型、自发辐射系数或光化学产率），
  右端只固定单一荧光团群体纯动态猝灭的 Stern–Volmer 定律（不引入爱因斯坦
  系数或简并度）。在明确声明的候选空间与显式桥前提
  `ChemRelation.bridgePremise`（同一跃迁、辐射本征通道、爱因斯坦 A/B 转换、
  非负性）下，两端可严格组合：右端本征速率解码为
  `k0 = A21 + knr = C*B21 + knr`；Stern–Volmer 常数变为
  `K_SV = kq/(C*B21 + knr)`，右端仿射恒等式成为
  `I0/I = 1 + (kq/(C*B21+knr))*q`；爱因斯坦单系数斜率 `kq/(C*B21)` 当且仅当
  `knr = 0`（纯辐射分支）时恢复；在该分支下，受激发射路线斜率等于带简并度
  权重的 $B_{12}$ 路线斜率，当且仅当左端细平衡成立；猝灭速率常数反解为
  `kq = K_SV*(C*B21 + knr)`。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

namespace ChemRelation

open Einstein SternVolmer

/-! ## Primary relation statement -/

/-- 【中文】**主关系陈述**。在显式桥前提下：
  1. 桥侧总衰变率 `(C*B21+knr) + kq*q`（右端 `totalDecayRate` 的解码）；
  2. 爱因斯坦 A/B 解码 `A21 = C*E.B21`；
  3. 右端 Stern–Volmer 常数 `K_SV = kq/(C*B21+knr)`；
  4. 右端仿射恒等式 `I0/I = 1 + K_SV*q`（引用
     `SternVolmer.sternVolmer_ratio_eq`）；
  5. 猝灭速率常数反解 `kq = K_SV*(C*B21+knr)`；
  6. 爱因斯坦单系数斜率 `kq/(C*B21)` 当且仅当 `knr = 0` 时等于真实斜率；
  7. 在 `knr = 0` 下，"受激发射路线斜率 = $B_{12}$ 路线斜率" 当且仅当左端
     细平衡 `g1*B12 = g2*B21`（引用左端
     `Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff` 的合成）；
  8. 在 `knr = 0` 下，实际斜率等于用左端辅助吸收系数写出的定义层斜率
     `absorptionRouteSlope`；
  9. 零猝灭剂浓度处截距为 1（右端 `sternVolmer_intercept`）；
 10. 桥侧斜率严格为正；
 11. `q>0` 时 `I0/I > 1`，即荧光下降方向（右端 `ratio_gt_one_of_pos`）；
 12. 总衰变率非零时寿命读数满足同一 Stern–Volmer 关系
     （右端 `sternVolmer_lifetime_ratio_eq`）。

[English] **Primary relation statement**. Under the explicit bridge premise:
  1. the bridge-side total decay rate `(C*B21+knr) + kq*q` (the decoding of the
     right `totalDecayRate`);
  2. the Einstein A/B decode `A21 = C*E.B21`;
  3. the right Stern–Volmer constant `K_SV = kq/(C*B21+knr)`;
  4. the right affine identity `I0/I = 1 + K_SV*q` (citing
     `SternVolmer.sternVolmer_ratio_eq`);
  5. the quencher-rate recovery `kq = K_SV*(C*B21+knr)`;
  6. the Einstein single-coefficient slope `kq/(C*B21)` equals the true slope
     if and only if `knr = 0`;
  7. for `knr = 0`, "stimulated-emission-route slope = $B_{12}$-route slope"
     if and only if the left detailed balance `g1*B12 = g2*B21` holds (the
     composition of the left
     `Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff`);
  8. for `knr = 0`, the actual slope equals the definitional slope
     `absorptionRouteSlope` written with the left auxiliary absorption
     coefficient;
  9. unit intercept at zero quencher concentration (the right
     `sternVolmer_intercept`);
 10. the bridge-side slope is strictly positive;
 11. for `q>0`, `I0/I > 1`, the fluorescence-decrease direction (the right
     `ratio_gt_one_of_pos`);
 12. whenever the total decay rate is nonzero, the lifetime reading satisfies
     the same Stern–Volmer identity (the right
     `sternVolmer_lifetime_ratio_eq`). -/
def ResultStatement (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ) : Prop :=
  bridgePremise E A21 C knr kq →
    SternVolmer.totalDecayRate (intrinsicDecayRate A21 knr) kq q
        = (C * E.B21 + knr) + kq * q ∧
    A21 = C * E.B21 ∧
    SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        = kq / (C * E.B21 + knr) ∧
    SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q
        = 1 + (kq / (C * E.B21 + knr)) * q ∧
    kq = SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq *
           (C * E.B21 + knr) ∧
    (SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        = SternVolmer.sternVolmerConstant (C * E.B21) kq ↔ knr = 0) ∧
    (knr = 0 →
      ((SternVolmer.sternVolmerConstant (C * E.B21) kq
          = (E.g2 / E.g1) * (kq / (C * E.B12))) ↔ E.isDetailedBalanced)) ∧
    (knr = 0 →
      SternVolmer.sternVolmerConstant (C * E.B21) kq =
        absorptionRouteSlope E C kq) ∧
    SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq 0 = 1 ∧
    0 < SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq ∧
    (0 < q → 1 < SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q) ∧
    (SternVolmer.totalDecayRate (intrinsicDecayRate A21 knr) kq q ≠ 0 →
      SternVolmer.lifetimeRatio (intrinsicDecayRate A21 knr) kq q
        = 1 + (kq / (C * E.B21 + knr)) * q)

/-- 【中文】**主声明**：把左端爱因斯坦细平衡与右端 Stern–Volmer 定律经显式
桥前提严格组合得到的主关系结论。
[English] **Primary declaration**: the main relation obtained by strictly
composing the left Einstein detailed-balance card with the right Stern–Volmer
card through the explicit bridge premise. -/
theorem Result (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ) :
    ResultStatement E A21 C knr kq q := by
  intro hb
  rcases hb with ⟨hC, hkq, hknr, hAB, hB12, hB21⟩
  have hk0 : intrinsicDecayRate A21 knr ≠ 0 :=
    intrinsicDecayRate_ne_zero E A21 C knr hC hknr hB21 hAB
  have hden : C * E.B21 + knr ≠ 0 := by
    have hpos : 0 < C * E.B21 := mul_pos hC hB21
    exact (by linarith : 0 < C * E.B21 + knr).ne'
  refine ⟨totalDecayRate_bridged E A21 C knr kq q hAB, hAB,
    sternVolmerConstant_bridged E A21 C knr kq hAB,
    sternVolmerRatio_bridged E A21 C knr kq q hAB hk0,
    kq_eq_slope_mul_rate E A21 C knr kq hAB hden,
    slope_eq_radiative_iff_pure E A21 C knr kq hC hkq hknr hB21 hAB,
    ?_, ?_,
    bridged_intercept E A21 C knr kq hC hknr hB21 hAB,
    bridgedSlope_pos E A21 C knr kq hC hkq hknr hB21 hAB,
    fun hq => bridged_ratio_gt_one E A21 C knr kq q hC hkq hknr hB21 hAB hq,
    fun hq => bridged_lifetime_eq E A21 C knr kq q hC hknr hB21 hAB hq⟩
  · intro hknr0
    have hK : SternVolmer.sternVolmerConstant (C * E.B21) kq
        = absorptionRouteSlope E C kq :=
      slope_eq_absorptionRouteSlope E C kq hC hkq hB21
    have hB : B12RouteSlope E C kq = absorptionRouteSlope E C kq ↔
        E.isDetailedBalanced :=
      B12RouteSlope_eq_absorptionRouteSlope_iff_card E C kq hC hkq hB12 hB21
    rw [hK, eq_comm]
    exact hB
  · intro hknr0
    have h := slope_eq_absorptionRouteSlope E C kq hC hkq hB21
    simpa [intrinsicDecayRate, hAB, hknr0] using h

/-! ## Compatibility boundary: nonzero nonradiative decay -/

/-- 【中文】**相容性边界**：若上能级存在严格正的本征非辐射速率 `knr > 0`，
则真实 Stern–Volmer 斜率严格小于爱因斯坦单系数预测
`kq/(C*B21)`，两者不相等。故纯辐射桥前提（B5）是承重的；在非辐射分支中
两端组合失效，且该差异可观测（斜率的严格下降）。
[English] **Compatibility boundary**: if the upper level has a strictly positive
intrinsic nonradiative rate `knr > 0`, the true Stern–Volmer slope is strictly
smaller than the Einstein single-coefficient prediction `kq/(C*B21)`, so the two
differ.  The purely radiative bridge clause (B5) is therefore load-bearing; in
the nonradiative branch the composition fails, and the failure is observable
(the slope decreases strictly). -/
theorem NonradiativeBoundary (E : Einstein.TwoLevelEinstein) (A21 C knr kq : ℝ)
    (hC : 0 < C) (hkq : 0 < kq) (hknr : 0 < knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21) :
    SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        ≠ SternVolmer.sternVolmerConstant (C * E.B21) kq ∧
    SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        < SternVolmer.sternVolmerConstant (C * E.B21) kq := by
  have hpos : 0 < C * E.B21 := mul_pos hC hB21
  have hlt : SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
      < SternVolmer.sternVolmerConstant (C * E.B21) kq := by
    rw [sternVolmerConstant_bridged E A21 C knr kq hAB]
    unfold SternVolmer.sternVolmerConstant
    rw [div_lt_div_iff₀ (by linarith : 0 < C * E.B21 + knr) hpos]
    nlinarith [mul_pos hkq hknr]
  refine ⟨?_, hlt⟩
  intro heq
  have hpure := (slope_eq_radiative_iff_pure E A21 C knr kq hC hkq
    (le_of_lt hknr) hB21 hAB).mp heq
  linarith

/-! ## Purely radiative regime -/

/-- 【中文】**极限退化陈述**：当非辐射速率 `knr = 0` 时，桥侧斜率退化为
爱因斯坦单系数形式 `kq/(C*B21)`，强度比退化为
`1 + (kq/(C*B21))*q`。
[English] **Regime-limit statement**: at zero nonradiative rate `knr = 0`, the
bridge-side slope degenerates to the Einstein single-coefficient form
`kq/(C*B21)` and the intensity ratio to `1 + (kq/(C*B21))*q`. -/
def RegimeLimitStatement (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ) : Prop :=
  bridgePremise E A21 C knr kq → knr = 0 →
    SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        = kq / (C * E.B21) ∧
    SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q
        = 1 + (kq / (C * E.B21)) * q

/-- 【中文】**极限退化定理**：纯辐射极限下，桥侧结果严格退化为只依赖
`C*B21` 的爱因斯坦形式。
[English] **Regime-limit theorem**: in the purely radiative limit the bridged
result degenerates strictly to the Einstein form depending only on `C*B21`. -/
theorem RegimeLimit (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ) :
    RegimeLimitStatement E A21 C knr kq q := by
  intro hb hknr0
  rcases hb with ⟨hC, hkq, hknr, hAB, hB12, hB21⟩
  have hk0 : intrinsicDecayRate A21 knr ≠ 0 :=
    intrinsicDecayRate_ne_zero E A21 C knr hC hknr hB21 hAB
  constructor
  · have h := sternVolmerConstant_bridged E A21 C knr kq hAB
    simpa [intrinsicDecayRate, hAB, hknr0] using h
  · have h := sternVolmerRatio_bridged E A21 C knr kq q hAB hk0
    simpa [intrinsicDecayRate, hAB, hknr0] using h

/-! ## Concrete witnesses -/

/-- 【中文】左端可满足性见证所打包的两能级数据：`g1 = 2`、`g2 = 1`、
`B12 = 1`、`B21 = 2`（左端 `nontriviality_witness` 的同一组数值）。
[English] The two-level data of the left satisfiability witness: `g1 = 2`,
`g2 = 1`, `B12 = 1`, `B21 = 2` (the numbers of the left
`nontriviality_witness`). -/
def witnessE : Einstein.TwoLevelEinstein where
  g1 := 2
  g2 := 1
  B12 := 1
  B21 := 2
  g1_pos := by norm_num
  g2_pos := by norm_num

/-- 【中文】细平衡失败的打包数据：`g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 1`
（左端 `nontriviality_counterexample` 的同一组数值）。
[English] Bundled data violating detailed balance: `g1 = 2`, `g2 = 1`,
`B12 = 1`, `B21 = 1` (the numbers of the left
`nontriviality_counterexample`). -/
def offBalanceE : Einstein.TwoLevelEinstein where
  g1 := 2
  g2 := 1
  B12 := 1
  B21 := 1
  g1_pos := by norm_num
  g2_pos := by norm_num

/-- 【中文】**非空具体见证**：取左端可满足性数据 `E = witnessE`、桥侧
`C = 1`、`A21 = 2`、`knr = 0`，以及右端示例参数 `kq = 3`、`q = 4`。此时桥前提
成立、细平衡成立，桥侧斜率 `3/2`，强度比 `7`，且两条吸收路线斜率相等。
数值与右端 `SternVolmer.Examples.exampleRatio_four`（`I0/I = 7`）和
`exampleConstant`（`K_SV = 3/2`）一致。
[English] **Non-empty concrete witness**: take the left satisfiability data
`E = witnessE`, bridge values `C = 1`, `A21 = 2`, `knr = 0`, and the right
example parameters `kq = 3`, `q = 4`.  The bridge premise and detailed balance
hold, the bridge-side slope is `3/2`, the intensity ratio is `7`, and the two
absorption-route slopes agree.  The numbers coincide with the right
`SternVolmer.Examples.exampleRatio_four` (`I0/I = 7`) and `exampleConstant`
(`K_SV = 3/2`). -/
theorem Witness :
    ∃ (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ),
      bridgePremise E A21 C knr kq ∧ knr = 0 ∧
      E.isDetailedBalanced ∧
      SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q = 7 ∧
      SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq = 3 / 2 ∧
      SternVolmer.sternVolmerConstant (C * E.B21) kq
        = (E.g2 / E.g1) * (kq / (C * E.B12)) := by
  refine ⟨witnessE, 2, 1, 0, 3, 4, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · unfold bridgePremise
    norm_num [witnessE]
  · norm_num [witnessE, Einstein.TwoLevelEinstein.isDetailedBalanced,
      Einstein.detailedBalance]
  · norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate,
      intrinsicDecayRate]
  · norm_num [SternVolmer.sternVolmerConstant, intrinsicDecayRate]
  · norm_num [SternVolmer.sternVolmerConstant, witnessE]

/-- 【中文】**离桥见证**：取细平衡失败的 `E = offBalanceE`、`C = 1`、
`kq = 3`。此时受激发射路线斜率为 `3`，$B_{12}$ 路线斜率为 `3/2`，两者不相等。
这证明核心双条件句的"仅当"方向有内容：没有细平衡就没有两条路线的一致。
[English] **Off-bridge witness**: take the detailed-balance-violating
`E = offBalanceE`, `C = 1`, `kq = 3`.  The stimulated-emission-route slope is
`3`, while the $B_{12}$-route slope is `3/2`; they differ.  This shows the
"only if" direction of the core biconditional has content: without detailed
balance the two routes do not agree. -/
theorem OffBridgeWitness :
    ∃ (E : Einstein.TwoLevelEinstein) (C kq : ℝ),
      0 < C ∧ 0 < kq ∧ 0 < E.B12 ∧ 0 < E.B21 ∧
      ¬ E.isDetailedBalanced ∧
      SternVolmer.sternVolmerConstant (C * E.B21) kq ≠
        (E.g2 / E.g1) * (kq / (C * E.B12)) := by
  refine ⟨offBalanceE, 1, 3, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · norm_num [offBalanceE]
  · norm_num [offBalanceE]
  · norm_num [offBalanceE, Einstein.TwoLevelEinstein.isDetailedBalanced,
      Einstein.detailedBalance]
  · norm_num [SternVolmer.sternVolmerConstant, offBalanceE]

/-- 【中文】**非辐射边界见证**：取 `E = witnessE`、`C = 1`、`A21 = 2`、
`knr = 1`、`kq = 3`、`q = 4`。桥前提成立，但真实斜率为 `1`、强度比为 `5`，
而爱因斯坦单系数斜率为 `3/2`、对应强度比 `7`。故非辐射分支中两端不可按纯
辐射公式组合。
[English] **Nonradiative-boundary witness**: take `E = witnessE`, `C = 1`,
`A21 = 2`, `knr = 1`, `kq = 3`, `q = 4`.  The bridge premise holds, but the
true slope is `1` and the intensity ratio `5`, whereas the Einstein
single-coefficient slope is `3/2` with ratio `7`.  In the nonradiative branch
the two endpoints cannot be composed by the purely radiative formula. -/
theorem NonradiativeWitness :
    ∃ (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ),
      bridgePremise E A21 C knr kq ∧ 0 < knr ∧
      SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq = 1 ∧
      SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q = 5 ∧
      SternVolmer.sternVolmerConstant (C * E.B21) kq = 3 / 2 := by
  refine ⟨witnessE, 2, 1, 1, 3, 4, ?_, by norm_num, ?_, ?_, ?_⟩
  · unfold bridgePremise
    norm_num [witnessE]
  · norm_num [SternVolmer.sternVolmerConstant, intrinsicDecayRate]
  · norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate,
      intrinsicDecayRate]
  · norm_num [SternVolmer.sternVolmerConstant, witnessE]

end ChemRelation
