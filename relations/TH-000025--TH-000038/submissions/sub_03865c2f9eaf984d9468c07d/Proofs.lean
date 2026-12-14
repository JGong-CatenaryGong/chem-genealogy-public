/-
  ChemRelation — algebraic proof module for the conditional composition between
  TH-000025 "Einstein A/B Coefficient Detailed-Balance Relation" v3 and
  TH-000038 "Stern–Volmer Quenching" v3.

  Everything here is real algebra on the bridge definitions in `Definitions.lean`
  plus the two accepted interfaces.  The only physical inputs are the explicit
  clauses of `ChemRelation.bridgePremise`; no consequence of either accepted
  card is assumed beyond its proved theorems, which are cited by name.

  Main bridge lemmas / 主要桥引理:
  * `intrinsicDecayRate_eq` — under B3, `k0 = A21 + knr = C * B21 + knr`;
  * `sternVolmerConstant_bridged` — the right endpoint's `K_SV` at that `k0`
    equals `kq / (C * B21 + knr)`;
  * `sternVolmerRatio_bridged` — the right card's affine identity
    `I0/I = 1 + K_SV * q` at the bridged rate (cites
    `SternVolmer.sternVolmer_ratio_eq`);
  * `slope_eq_radiative_iff_pure` — the Einstein single-coefficient slope
    `kq/(C*B21)` is recovered **iff** the intrinsic decay is purely radiative;
  * `slopeAgreement_iff_detailedBalance` — in the purely radiative case, the
    emission-route slope equals the $B_{12}$-route slope **iff** the left
    endpoint's detailed balance holds;
  * `slope_eq_absorptionRouteSlope` — the auxiliary left coefficient
    `E.absorptionCoefficient` always gives the same slope in the purely
    radiative case (definitional route);
  * positivity, intercept, direction and lifetime corollaries.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions

namespace ChemRelation

open Einstein SternVolmer

/-! ## B3 decode: the intrinsic rate seen by Stern–Volmer -/

/-- 【中文】在 B3（`A21 = C * E.B21`）下，上能级的总本征衰变速率等于
`C * E.B21 + knr`。
[English] Under B3 (`A21 = C * E.B21`) the upper level's total intrinsic decay
rate equals `C * E.B21 + knr`. -/
theorem intrinsicDecayRate_eq (E : Einstein.TwoLevelEinstein) (A21 C knr : ℝ)
    (hAB : A21 = C * E.B21) :
    intrinsicDecayRate A21 knr = C * E.B21 + knr := by
  unfold intrinsicDecayRate
  rw [hAB]

/-- 【中文】在 B3、`C>0`、`knr≥0`、`B21>0` 下总本征衰变速率严格为正。
[English] Under B3, `C>0`, `knr≥0` and `B21>0`, the total intrinsic decay rate
is strictly positive. -/
theorem intrinsicDecayRate_pos (E : Einstein.TwoLevelEinstein) (A21 C knr : ℝ)
    (hC : 0 < C) (hknr : 0 ≤ knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21) :
    0 < intrinsicDecayRate A21 knr := by
  rw [intrinsicDecayRate_eq E A21 C knr hAB]
  have : 0 < C * E.B21 := mul_pos hC hB21
  linarith

/-- 【中文】总本征衰变速率非零（正性的直接推论），供右端主定理的
`k0 ≠ 0` 假设使用。
[English] The total intrinsic decay rate is nonzero (immediate from positivity),
supplying the right endpoint's `k0 ≠ 0` hypothesis. -/
theorem intrinsicDecayRate_ne_zero (E : Einstein.TwoLevelEinstein) (A21 C knr : ℝ)
    (hC : 0 < C) (hknr : 0 ≤ knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21) :
    intrinsicDecayRate A21 knr ≠ 0 :=
  ne_of_gt (intrinsicDecayRate_pos E A21 C knr hC hknr hB21 hAB)

/-- 【中文】桥侧总衰变率的显式形式：
`totalDecayRate (A21+knr) kq q = (C*B21+knr) + kq*q`。
[English] Explicit bridged total decay rate:
`totalDecayRate (A21+knr) kq q = (C*B21+knr) + kq*q`. -/
theorem totalDecayRate_bridged (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ)
    (hAB : A21 = C * E.B21) :
    SternVolmer.totalDecayRate (intrinsicDecayRate A21 knr) kq q
      = (C * E.B21 + knr) + kq * q := by
  unfold SternVolmer.totalDecayRate
  rw [intrinsicDecayRate_eq E A21 C knr hAB]

/-- 【中文】右端 Stern–Volmer 常数在桥侧速率处的值：
`K_SV = kq / (C*B21 + knr)`。
[English] The right endpoint's Stern–Volmer constant at the bridged rate:
`K_SV = kq / (C*B21 + knr)`. -/
theorem sternVolmerConstant_bridged (E : Einstein.TwoLevelEinstein)
    (A21 C knr kq : ℝ) (hAB : A21 = C * E.B21) :
    SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
      = kq / (C * E.B21 + knr) := by
  unfold SternVolmer.sternVolmerConstant
  rw [intrinsicDecayRate_eq E A21 C knr hAB]

/-- 【中文】右端主定理 `SternVolmer.sternVolmer_ratio_eq` 在桥侧速率处的
形式：`I0/I = 1 + (kq/(C*B21+knr))*q`。
[English] The right endpoint's main theorem
`SternVolmer.sternVolmer_ratio_eq` at the bridged rate:
`I0/I = 1 + (kq/(C*B21+knr))*q`. -/
theorem sternVolmerRatio_bridged (E : Einstein.TwoLevelEinstein)
    (A21 C knr kq q : ℝ) (hAB : A21 = C * E.B21)
    (hk0 : intrinsicDecayRate A21 knr ≠ 0) :
    SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q
      = 1 + (kq / (C * E.B21 + knr)) * q := by
  rw [SternVolmer.sternVolmer_ratio_eq _ _ _ hk0,
    sternVolmerConstant_bridged E A21 C knr kq hAB]

/-- 【中文】猝灭速率常数的反解：`kq = K_SV * (C*B21 + knr)`。即由可测的
Stern–Volmer 斜率与左端爱因斯坦系数（及桥侧转换因子）恢复双分子猝灭速率常数。
[English] Recovery of the quenching rate constant:
`kq = K_SV * (C*B21 + knr)`, i.e. the bimolecular quenching rate constant is
recovered from the measurable Stern–Volmer slope and the left endpoint's
Einstein coefficient (with the bridge conversion factor). -/
theorem kq_eq_slope_mul_rate (E : Einstein.TwoLevelEinstein)
    (A21 C knr kq : ℝ) (hAB : A21 = C * E.B21)
    (hden : C * E.B21 + knr ≠ 0) :
    kq = SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        * (C * E.B21 + knr) := by
  rw [sternVolmerConstant_bridged E A21 C knr kq hAB]
  field_simp [hden]

/-! ## The purely radiative criterion -/

/-- 【中文】爱因斯坦单系数斜率 `kq/(C*B21)` 与桥侧真实斜率
`kq/(C*B21+knr)` 相等，当且仅当 `knr = 0`。因此"纯辐射本征衰变"是承重的
桥前提，非零非辐射速率会严格改变 Stern–Volmer 斜率。
[English] The Einstein single-coefficient slope `kq/(C*B21)` equals the true
bridged slope `kq/(C*B21+knr)` if and only if `knr = 0`.  The purely radiative
intrinsic decay is therefore a load-bearing bridge premise: a nonzero
nonradiative rate changes the Stern–Volmer slope strictly. -/
theorem slope_eq_radiative_iff_pure (E : Einstein.TwoLevelEinstein)
    (A21 C knr kq : ℝ) (hC : 0 < C) (hkq : 0 < kq) (hknr : 0 ≤ knr)
    (hB21 : 0 < E.B21) (hAB : A21 = C * E.B21) :
    SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq
        = SternVolmer.sternVolmerConstant (C * E.B21) kq ↔ knr = 0 := by
  have hY : C * E.B21 ≠ 0 := (mul_pos hC hB21).ne'
  have hX : C * E.B21 + knr ≠ 0 := by
    have : 0 < C * E.B21 := mul_pos hC hB21
    linarith
  rw [sternVolmerConstant_bridged E A21 C knr kq hAB]
  unfold SternVolmer.sternVolmerConstant
  rw [div_eq_div_iff hX hY]
  constructor
  · intro h
    have hzero : kq * knr = 0 := by nlinarith
    exact (mul_eq_zero.mp hzero).resolve_left hkq.ne'
  · intro h
    rw [h]
    ring

/-! ## The two absorption routes and detailed balance -/

/-- 【中文】**核心双条件句**（纯辐射桥）：在 `C>0`、`kq>0`、`B12>0`、`B21>0`
下，受激发射路线斜率 `K_SV = kq/(C*B21)` 等于 $B_{12}$ 路线斜率
$(g_2/g_1)\,k_q/(C\,B_{12})$，当且仅当左端的带简并度细平衡
`g1*B12 = g2*B21` 成立。即细平衡恰好是"两条吸收路线给出同一 Stern–Volmer
斜率"的条件。
[English] **Core biconditional** (purely radiative bridge): for `C>0`, `kq>0`,
`B12>0`, `B21>0`, the stimulated-emission-route slope `K_SV = kq/(C*B21)` equals
the $B_{12}$-route slope $(g_2/g_1)\,k_q/(C\,B_{12})$ if and only if the left
endpoint's degeneracy-weighted detailed balance `g1*B12 = g2*B21` holds.  Thus
detailed balance is exactly the condition under which the two absorption routes
give the same Stern–Volmer slope. -/
theorem slopeAgreement_iff_detailedBalance (E : Einstein.TwoLevelEinstein)
    (C kq : ℝ) (hC : 0 < C) (hkq : 0 < kq)
    (hB12 : 0 < E.B12) (hB21 : 0 < E.B21) :
    SternVolmer.sternVolmerConstant (C * E.B21) kq = B12RouteSlope E C kq ↔
      E.isDetailedBalanced := by
  unfold B12RouteSlope SternVolmer.sternVolmerConstant
    Einstein.TwoLevelEinstein.isDetailedBalanced Einstein.detailedBalance
  field_simp [hC.ne', hkq.ne', hB12.ne', hB21.ne',
    E.g1_ne_zero, E.g2_ne_zero]

/-- 【中文】**定义层路线**（纯辐射桥）：左端卡片的辅助吸收系数
`E.absorptionCoefficient = (g2/g1)*B21` 给出的斜率
`absorptionRouteSlope` 恒等于 `kq/(C*B21)`，不需要细平衡。它与
`B12RouteSlope` 的差别正是 `E.absorptionCoefficient = B12` 是否成立，
即左端主定理的双条件句。
[English] **Definitional route** (purely radiative bridge): the slope
`absorptionRouteSlope` written with the left card's auxiliary coefficient
`E.absorptionCoefficient = (g2/g1)*B21` equals `kq/(C*B21)` identically, with
no detailed balance needed.  Its difference from `B12RouteSlope` is exactly
whether `E.absorptionCoefficient = B12`, i.e. the left card's biconditional. -/
theorem slope_eq_absorptionRouteSlope (E : Einstein.TwoLevelEinstein)
    (C kq : ℝ) (hC : 0 < C) (hkq : 0 < kq) (hB21 : 0 < E.B21) :
    SternVolmer.sternVolmerConstant (C * E.B21) kq =
      absorptionRouteSlope E C kq := by
  unfold absorptionRouteSlope SternVolmer.sternVolmerConstant
    Einstein.TwoLevelEinstein.absorptionCoefficient Einstein.absorptionCoefficient
  field_simp [hC.ne', hkq.ne', hB21.ne', E.g1_ne_zero, E.g2_ne_zero]

/-- 【中文】把左端主定理 `Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff`
接入桥：`B12RouteSlope` 与定义层吸收路线斜率相等，等价于左端细平衡；这是
`slope_eq_absorptionRouteSlope` 与左端双条件句的直接合成。
[English] Plugging the left main theorem
`Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff` into the bridge:
`B12RouteSlope` equals the definitional absorption-route slope iff the left
detailed balance holds — the direct composition of
`slope_eq_absorptionRouteSlope` with the left biconditional. -/
theorem B12RouteSlope_eq_absorptionRouteSlope_iff (E : Einstein.TwoLevelEinstein)
    (C kq : ℝ) (hC : 0 < C) (hkq : 0 < kq)
    (hB12 : 0 < E.B12) (hB21 : 0 < E.B21) :
    B12RouteSlope E C kq = absorptionRouteSlope E C kq ↔ E.isDetailedBalanced := by
  rw [eq_comm, ← slope_eq_absorptionRouteSlope E C kq hC hkq hB21]
  exact slopeAgreement_iff_detailedBalance E C kq hC hkq hB12 hB21

/-! ## Positivity, intercept, direction, lifetime -/

/-- 【中文】桥侧 Stern–Volmer 常数为正。
[English] The bridge-side Stern–Volmer constant is positive. -/
theorem bridgedSlope_pos (E : Einstein.TwoLevelEinstein) (A21 C knr kq : ℝ)
    (hC : 0 < C) (hkq : 0 < kq) (hknr : 0 ≤ knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21) :
    0 < SternVolmer.sternVolmerConstant (intrinsicDecayRate A21 knr) kq := by
  rw [sternVolmerConstant_bridged E A21 C knr kq hAB]
  apply div_pos hkq
  have : 0 < C * E.B21 := mul_pos hC hB21
  linarith

/-- 【中文】桥侧强度比在零猝灭剂浓度处等于 1（右端截距定理）。
[English] The bridge-side intensity ratio equals 1 at zero quencher
concentration (the right endpoint's intercept theorem). -/
theorem bridged_intercept (E : Einstein.TwoLevelEinstein) (A21 C knr kq : ℝ)
    (hC : 0 < C) (hknr : 0 ≤ knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21) :
    SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq 0 = 1 :=
  SternVolmer.sternVolmer_intercept _ _ (intrinsicDecayRate_ne_zero E A21 C knr hC hknr hB21 hAB)

/-- 【中文】桥侧强度比严格大于 1（荧光下降方向），当 `q>0`；引用右端
`ratio_gt_one_of_pos`。
[English] The bridge-side intensity ratio is strictly greater than 1 (the
fluorescence-decrease direction) when `q>0`, citing the right endpoint's
`ratio_gt_one_of_pos`. -/
theorem bridged_ratio_gt_one (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ)
    (hC : 0 < C) (hkq : 0 < kq) (hknr : 0 ≤ knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21) (hq : 0 < q) :
    1 < SternVolmer.sternVolmerRatio (intrinsicDecayRate A21 knr) kq q :=
  SternVolmer.ratio_gt_one_of_pos _ _ _
    (intrinsicDecayRate_pos E A21 C knr hC hknr hB21 hAB) hkq hq

/-- 【中文】桥侧寿命读数满足同一 Stern–Volmer 关系（右端寿命定理），
条件是总衰变率非零。
[English] The bridge-side lifetime reading satisfies the same Stern–Volmer
relation (the right endpoint's lifetime theorem) whenever the total decay rate
is nonzero. -/
theorem bridged_lifetime_eq (E : Einstein.TwoLevelEinstein) (A21 C knr kq q : ℝ)
    (hC : 0 < C) (hknr : 0 ≤ knr) (hB21 : 0 < E.B21)
    (hAB : A21 = C * E.B21)
    (hq : SternVolmer.totalDecayRate (intrinsicDecayRate A21 knr) kq q ≠ 0) :
    SternVolmer.lifetimeRatio (intrinsicDecayRate A21 knr) kq q
      = 1 + (kq / (C * E.B21 + knr)) * q := by
  rw [SternVolmer.sternVolmer_lifetime_ratio_eq _ _ _
      (intrinsicDecayRate_ne_zero E A21 C knr hC hknr hB21 hAB) hq,
    sternVolmerConstant_bridged E A21 C knr kq hAB]

end ChemRelation

namespace ChemRelation

/-! ## Explicit use of the left main biconditional -/

/-- 【中文】**卡片层桥引理**：把左端主定理
`Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff` 直接接入桥。两条吸收
路线斜率相等，当且仅当左端卡片的辅助吸收系数等于 `B12`，而当且仅当左端细平衡。
第一步是纯代数（辅助系数就是 `(g2/g1)*B21`），第二步逐字引用左端主定理。
[English] **Card-level bridge lemma**: the left main theorem
`Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff` plugged directly into
the bridge.  The two absorption-route slopes agree iff the left card's auxiliary
absorption coefficient equals `B12`, which in turn holds iff the left detailed
balance holds.  The first step is pure algebra (the auxiliary coefficient is
`(g2/g1)*B21`); the second cites the left main theorem verbatim. -/
theorem B12RouteSlope_eq_absorptionRouteSlope_iff_card (E : Einstein.TwoLevelEinstein)
    (C kq : ℝ) (hC : 0 < C) (hkq : 0 < kq)
    (hB12 : 0 < E.B12) (hB21 : 0 < E.B21) :
    B12RouteSlope E C kq = absorptionRouteSlope E C kq ↔ E.isDetailedBalanced := by
  have hroute : B12RouteSlope E C kq = absorptionRouteSlope E C kq ↔
      E.absorptionCoefficient = E.B12 := by
    unfold B12RouteSlope absorptionRouteSlope
      Einstein.TwoLevelEinstein.absorptionCoefficient Einstein.absorptionCoefficient
    field_simp [hC.ne', hkq.ne', hB12.ne', hB21.ne', E.g1_ne_zero, E.g2_ne_zero]
  rw [hroute]
  exact Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff E

end ChemRelation
