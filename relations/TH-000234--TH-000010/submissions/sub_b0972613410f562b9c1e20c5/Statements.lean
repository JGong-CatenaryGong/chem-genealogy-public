/-
  Main declaration for the relation between TH-000234 (RIMCONF) and
  TH-000010 (RACI).

  The result proved here is a **conditional composition** in an explicit
  candidate space.  The candidate space consists of a RIMCONF hard-confinement
  model `M` (a configuration space, free-energy function, common reactant
  reference, accessible domains `Dagg ⊆ Dsol`, and selected funnel `C`), a
  RACI shared parameter group `p` (positive `k_r`, `A_nr`, `T`, and kernel
  `k_B`), and the explicit bridge `B : AccessBridge M A kB T p`.

  Under the bridge:

  1. RIMCONF's domain inclusion gives `B(Dsol) ≤ B(Dagg)`.
  2. RACI's shared-parameter theorem turns the strict bridge hypothesis
     `B_sol < B_agg` into strict decrease of the nonradiative rate and strict
     increase of the quantum yield.
  3. On finite bridged barriers, the RIMCONF rate `k(D)` is exactly the RACI
     nonradiative rate at `B_access = B(D)`.
  4. RIMCONF's rate inequality `k(Dagg) ≤ k(Dsol)` holds for the same shared
     parameters.
  5. RACI's bidirectional criterion identifies strict yield increase with
     strict barrier increase inside the model.

  The construction is conditional: RIMCONF proves only the non-strict barrier
  order, so the strict increase is an explicit bridge hypothesis (BP3), not a
  consequence of RIMCONF.  RACI has no geometric barrier or domain model, so
  it does not by itself produce the left-hand model.

  本文件给出 TH-000234 与 TH-000010 关系的主声明与具体见证。此处证明的是
  显式候选空间内的**条件组合**：候选空间由 RIMCONF 硬约束模型 `M`、RACI
  共享参数组 `p` 以及显式桥 `B : AccessBridge M A kB T p` 组成。桥下：
  (1) 左侧域包含给出 `B(Dsol) ≤ B(Dagg)`；
  (2) 右侧共享参数定理把严格桥假设 `B_sol < B_agg` 变成非辐射速率严格下降
  与量子产额严格上升；
  (3) 在有限桥接势垒上，左侧速率 `k(D)` 恰等于右侧在
  `B_access = B(D)` 处的非辐射速率；
  (4) 左侧速率不等式 `k(Dagg) ≤ k(Dsol)` 对同一组共享参数成立；
  (5) 右侧双向判据把模型内量子产额严格上升识别为势垒严格上升。
  该构造是条件性的：RIMCONF 只证明非严格势垒序，严格升高是显式桥前提
  （BP3），不是 RIMCONF 的推论；RACI 没有几何势垒与域模型，不能单独产生
  左侧模型。
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- The bundled conclusions of `ChemRelation.Result`.  Every field is a
proposition, so this structure lives in `Prop` and can be the return type of
a theorem.

  `ChemRelation.Result` 的打包结论；所有字段都是命题，故该结构位于 `Prop`，
  可作为定理的返回类型。 -/
structure CompositionResult {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T : ℝ) (p : RACI.SharedParams) (B : AccessBridge M A kB T p) : Prop where
  /-- RIMCONF barrier monotonicity from domain inclusion. -/
  barrier_mono :
    RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg
  /-- RACI strict decrease of the nonradiative rate. -/
  raci_rate_strict :
    RACI.nonradiativeRate p.Anr B.Bagg p.kB p.T <
      RACI.nonradiativeRate p.Anr B.Bsol p.kB p.T
  /-- RACI strict increase of the quantum yield. -/
  raci_yield_strict : p.yieldAt B.Bsol < p.yieldAt B.Bagg
  /-- RACI bidirectional yield/barrier criterion in the model. -/
  raci_yield_iff : p.yieldAt B.Bsol < p.yieldAt B.Bagg ↔ B.Bsol < B.Bagg
  /-- The left-hand aggregate rate is the RACI nonradiative rate at `Bagg`. -/
  rate_dagg_eq :
    RIMCONF.domainRate M A kB T M.Dagg =
      RACI.nonradiativeRate p.Anr B.Bagg p.kB p.T
  /-- The left-hand solution rate is the RACI nonradiative rate at `Bsol`. -/
  rate_sol_eq :
    RIMCONF.domainRate M A kB T M.Dsol =
      RACI.nonradiativeRate p.Anr B.Bsol p.kB p.T
  /-- RIMCONF rate inequality under the same shared parameters. -/
  rate_le :
    RIMCONF.domainRate M A kB T M.Dagg ≤
      RIMCONF.domainRate M A kB T M.Dsol

/-- **Primary declaration: conditional composition of RIMCONF (TH-000234) and
RACI (TH-000010) under the explicit access bridge.**

Let `M` be a RIMCONF hard-confinement model on a configuration space `Q`, let
`p` be a RACI shared parameter group with positive `k_r`, `A_nr`, `T`, and let
`B : AccessBridge M A kB T p` record the finite barrier identification, the
strict barrier gap `B_sol < B_agg`, and the identification of the left
Arrhenius parameters with the RACI shared parameters.  Then:

* `B(Dsol) ≤ B(Dagg)` (RIMCONF);
* the RACI shared-parameter nonradiative rate strictly decreases and the
  quantum yield strictly increases from solution to aggregate;
* `Φ_sol < Φ_agg ↔ B_sol < B_agg` in the model;
* on the finite bridged barriers the RIMCONF domain rates equal the RACI
  nonradiative rates, and the RIMCONF rate inequality holds.

The strict barrier gap is a bridge hypothesis because RIMCONF's
`barrier_agg_ge_sol` supplies only the non-strict inequality.  The result is
therefore not an unconditional equivalence or implication between the two
theories.

  **主声明：在显式可达桥下 RIMCONF（TH-000234）与 RACI（TH-000010）的条件
  组合。** 设 `M` 为构型空间 `Q` 上的 RIMCONF 硬约束模型，`p` 为具有正
  `k_r`、`A_nr`、`T` 的 RACI 共享参数组，`B : AccessBridge M A kB T p`
  记录有限势垒识别、严格势垒差 `B_sol < B_agg` 以及左侧 Arrhenius 参数
  与 RACI 共享参数的识别。则上述五组结论成立。严格势垒差是桥前提，因为
  RIMCONF 的 `barrier_agg_ge_sol` 只给出非严格不等式；因此本结果不是两理论
  间的无条件等价或蕴含。 -/
theorem Result {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T : ℝ) (p : RACI.SharedParams) (B : AccessBridge M A kB T p) :
    CompositionResult M A kB T p B := by
  have hApos : 0 < A := by
    rw [B.A_eq]
    exact p.Anr_pos
  have hkBpos : 0 < kB := by
    rw [B.kB_eq]
    exact p.kB_pos
  have hTpos : 0 < T := by
    rw [B.T_eq]
    exact p.T_pos
  have hbarrier : RIMCONF.domainBarrier M M.Dsol ≤
      RIMCONF.domainBarrier M M.Dagg :=
    RIMCONF.barrier_agg_ge_sol M B.agg_nonempty
  have hRACI := RACI.raci_mechanism_of_shared p B.Bsol_lt_Bagg
  have hRACIrate :
      RACI.nonradiativeRate p.Anr B.Bagg p.kB p.T <
        RACI.nonradiativeRate p.Anr B.Bsol p.kB p.T := by
    simpa [RACI.SharedParams.rate] using hRACI.1
  have hRACIyield : p.yieldAt B.Bsol < p.yieldAt B.Bagg := hRACI.2
  have hRACIiff : p.yieldAt B.Bsol < p.yieldAt B.Bagg ↔ B.Bsol < B.Bagg := by
    have h := RACI.yield_gt_iff_barrier_gt p.kr p.Anr p.kB p.T
      B.Bsol B.Bagg p.kr_pos p.Anr_pos p.kB_pos p.T_pos
    simpa [RACI.SharedParams.yieldAt, RACI.SharedParams.rate] using h
  have hrateDagg :
      RIMCONF.domainRate M A kB T M.Dagg =
        RACI.nonradiativeRate p.Anr B.Bagg p.kB p.T :=
    domainRate_eq_raci_of_barrier M A kB T p B B.Bagg_eq
  have hrateDsol :
      RIMCONF.domainRate M A kB T M.Dsol =
        RACI.nonradiativeRate p.Anr B.Bsol p.kB p.T :=
    domainRate_eq_raci_of_barrier M A kB T p B B.Bsol_eq
  have hrate :
      RIMCONF.domainRate M A kB T M.Dagg ≤
        RIMCONF.domainRate M A kB T M.Dsol :=
    RIMCONF.rate_agg_le_sol M hApos hkBpos hTpos
  exact
    { barrier_mono := hbarrier
      raci_rate_strict := hRACIrate
      raci_yield_strict := hRACIyield
      raci_yield_iff := hRACIiff
      rate_dagg_eq := hrateDagg
      rate_sol_eq := hrateDsol
      rate_le := hrate }

namespace Witness

/-- Explicit bridge for the concrete RIMCONF witness `witnessSolModel` and the
RACI unit-normalized parameter group.  The concreteness is:

* `Q = Bool`, `F false = 0`, `F true = 2`, `Dsol = univ`, `Dagg = {true}`,
  `C = univ`, `FR = 0`;
* `Bsol = 0`, `Bagg = 2`, `A = kB = T = 1`;
* `p = RACI.unitShared` has `kr = Anr = T = kB = 1`.

  RIMCONF 具体见证 `witnessSolModel` 与 RACI 单位归一化参数组的显式桥。
  具体数据为 `Q = Bool`、`F false = 0`、`F true = 2`、`Dsol = univ`、
  `Dagg = {true}`、`C = univ`、`FR = 0`，势垒 `0` 与 `2`，参数均为 `1`。 -/
def unitBridge : AccessBridge RIMCONF.witnessSolModel 1 1 1 RACI.unitShared where
  sol_nonempty := by
    refine ⟨false, ?_⟩
    simp [RIMCONF.witnessSolModel]
  agg_nonempty := by
    refine ⟨true, ?_⟩
    simp [RIMCONF.witnessSolModel]
  Bsol := 0
  Bagg := 2
  Bsol_eq := RIMCONF.witness_sol_barrier
  Bagg_eq := RIMCONF.witness_agg_barrier
  Bsol_lt_Bagg := by norm_num
  A_eq := rfl
  kB_eq := rfl
  T_eq := rfl

/-- **Non-empty concrete witness.**  The primary result instantiates at
`Q = Bool`, `F false = 0`, `F true = 2`, `Dsol = univ`, `Dagg = {true}`,
`C = univ`, `Bsol = 0`, `Bagg = 2`, `A = kB = T = 1`, and the RACI
unit-normalized shared parameters.  The conclusions become the concrete
strict inequalities
`nonradiativeRate 1 2 1 1 < nonradiativeRate 1 0 1 1` and
`quantumYield 1 (nonradiativeRate 1 0 1 1) <
 quantumYield 1 (nonradiativeRate 1 2 1 1)`,
and the concrete rate identifications `k(Dagg) = nonradiativeRate 1 2 1 1`,
`k(Dsol) = nonradiativeRate 1 0 1 1`.  Thus the bridge and the theorem's
hypotheses are jointly satisfiable and the conclusion is not vacuous.

  **非空具体见证。** 主结果在 `Bool` 上取 `F false = 0`、`F true = 2`、
  `Dsol = univ`、`Dagg = {true}`、`C = univ`、势垒 `0` 与 `2`、参数全为
  `1` 的模型与 RACI 单位归一化共享参数。结论化为具体严格不等式与两条速率
  识别等式，故桥与定理假设可同时满足，结论非空泛。 -/
theorem witness_Result :
    RACI.nonradiativeRate 1 2 1 1 <
      RACI.nonradiativeRate 1 0 1 1 ∧
    RACI.quantumYield 1 (RACI.nonradiativeRate 1 0 1 1) <
      RACI.quantumYield 1 (RACI.nonradiativeRate 1 2 1 1) ∧
    RIMCONF.domainRate RIMCONF.witnessSolModel 1 1 1
        RIMCONF.witnessSolModel.Dagg = RACI.nonradiativeRate 1 2 1 1 ∧
    RIMCONF.domainRate RIMCONF.witnessSolModel 1 1 1
        RIMCONF.witnessSolModel.Dsol = RACI.nonradiativeRate 1 0 1 1 := by
  have h := Result RIMCONF.witnessSolModel 1 1 1 RACI.unitShared unitBridge
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [unitBridge, RACI.unitShared, RACI.SharedParams.rate,
      RACI.SharedParams.ofRaw, RACI.SharedParams.kB, RACI.unitConstants]
      using h.raci_rate_strict
  · simpa [unitBridge, RACI.unitShared, RACI.SharedParams.yieldAt,
      RACI.SharedParams.rate, RACI.SharedParams.ofRaw,
      RACI.SharedParams.kB, RACI.unitConstants]
      using h.raci_yield_strict
  · simpa [unitBridge, RACI.unitShared, RACI.SharedParams.ofRaw,
      RACI.SharedParams.kB, RACI.unitConstants] using h.rate_dagg_eq
  · simpa [unitBridge, RACI.unitShared, RACI.SharedParams.ofRaw,
      RACI.SharedParams.kB, RACI.unitConstants] using h.rate_sol_eq

end Witness

end

end ChemRelation
