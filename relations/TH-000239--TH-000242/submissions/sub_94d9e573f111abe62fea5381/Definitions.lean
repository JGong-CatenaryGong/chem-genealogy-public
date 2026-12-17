/-
  ChemRelation — relation between TH-000239 (EXCIMERKIN: Dynamic Excimer
  Formation and Delayed Long-Wavelength Emission) and TH-000242 (ESIPT:
  Excited-State Intramolecular Proton Transfer Population and
  Isotope-Dependent Yield).

  Bridge layer / 桥接层.

  Both accepted formalizations describe the same abstract irreversible
  two-state first-order population network

    X' = -(a + b) X,   Y' = b X - c Y,   X(0) = N0,   Y(0) = 0,

  in which the intermediate species `X` decays with total rate `Γ = a + b`,
  the terminal species `Y` is formed from `X` at rate `b` and is lost at rate
  `c`.  The left artifact names the species `N_M` (excited monomer) and `N_D`
  (excimer) with rates `kM`, `kfM = k_f[M]` and `kD`; the right artifact names
  them `N` (normal form) and `T` (tautomer) with rates `k_N`, `k_PT` and
  `k_T`.  The explicit bridge premise `bridgePremise p kM kfM kD` identifies
  the rate parameters (`kM = p.k_N`, `kfM = p.k_PT`, `kD = p.k_T`); it is not
  derived from either interface and is kept as an explicit hypothesis of
  `ChemRelation.Result`.  Under this bridge, the rate combination `Γ`, the
  closed-form trajectories, the ODE solution predicates and the main
  qualitative predictions coincide; the left unique-maximum theorem transfers
  to the right tautomer trajectory and the right integrated-yield and isotope
  results transfer to the left excimer model.  The left degenerate branch
  `Γ = k_D` is not covered by the right formalization's nondegenerate
  domain `Γ ≠ k_T`.

  左工件（TH-000239）与右工件（TH-000242）形式化的是同一个抽象不可逆两态
  一级布居网络

    `X' = -(a + b) X`, `Y' = b X - c Y`, `X(0) = N0`, `Y(0) = 0`,

  其中间物种 `X` 以总速率 `Γ = a + b` 衰减，末端物种 `Y` 以速率 `b` 由
  `X` 形成并以速率 `c` 损失。左工件把物种记作 `N_M`（激发单体）与 `N_D`
  （激基缔合物），速率记作 `kM`、`kfM = k_f[M]`、`kD`；右工件把物种记作
  `N`（正常形）与 `T`（互变异构形），速率记作 `k_N`、`k_PT`、`k_T`。
  显式桥前提 `bridgePremise p kM kfM kD` 识别速率参数
  （`kM = p.k_N`、`kfM = p.k_PT`、`kD = p.k_T`）；它不能由任一张接口推出，
  作为 `ChemRelation.Result` 的显式假设保留。在该桥下，速率组合 `Γ`、闭式
  轨迹、ODE 解谓词以及主要定性结论一致；左工件唯一极大值定理可迁移到右工件
  互变异构形轨迹，右工件积分产率与同位素结论可迁移到左工件激基缔合物模型。
  左工件简并分支 `Γ = k_D` 不在右工件非简并适用域 `Γ ≠ k_T` 内。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

open MeasureTheory Filter

open scoped Topology

namespace ChemRelation

/-- Unit/coordinate convention for the relation: both sides use one coherent
population unit for all populations, one coherent time unit (s) and the same
inverse-time unit (s⁻¹) for every first-order rate constant and for `Γ`.
Time is a real variable on both sides; dynamical statements are read on the
physical domain `t ≥ 0` and the right integral theorems integrate over
`(0, ∞)`.  No numerical conversion, scaling factor or unit change is
introduced.

关系单位/坐标约定：两侧所有布居取同一相干布居单位，时间取同一相干单位
（s），所有一级速率常数与 `Γ` 取同一逆时间单位（s⁻¹）。两侧时间变量均为
实数；动力学陈述在物理时间域 `t ≥ 0` 上解读，右工件积分定理在 `(0, ∞)`
上积分。不引入任何数值换算、缩放因子或单位变换。 -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "N_M ↔ N, N_D ↔ T, N0 ↔ N0, kM ↔ k_N, kfM ↔ k_PT, kD ↔ k_T, Γ"
  unit := "one coherent population unit for N_M, N_D, N, T, N0; all rates in s⁻¹; time in s"
  reference := "homogeneous irreversible two-state first-order population network with N(0)=N0, T(0)=0 and irreversible terminal loss; no reverse processes"

/-- **Explicit bridge premise.**  The left EXCIMERKIN rate parameters
`(kM, kfM, kD)` are identified field-by-field with the right ESIPT rate record
`p : ESIPT.Params`: monomer loss `kM = p.k_N`, excimer formation
`kfM = p.k_PT`, excimer loss `kD = p.k_T`.  This parameter identification is
not derived from either accepted interface and is retained as the explicit
hypothesis `hbridge` of `ChemRelation.Result`.

**显式桥前提。** 左工件 EXCIMERKIN 的速率参数 `(kM, kfM, kD)` 与右工件
ESIPT 的速率记录 `p : ESIPT.Params` 逐字段识别：单体损失 `kM = p.k_N`、
激基缔合物形成 `kfM = p.k_PT`、激基缔合物损失 `kD = p.k_T`。该参数识别
不能由任一张已接受接口推出，作为 `ChemRelation.Result` 的显式假设
`hbridge` 保留。 -/
def bridgePremise (p : ESIPT.Params) (kM kfM kD : ℝ) : Prop :=
  kM = p.k_N ∧ kfM = p.k_PT ∧ kD = p.k_T

/-- Right-hand ODE solution predicate written in the right interface's own
conventions: `N'(t) = -(Γ p) N(t)`,
`T'(t) = k_PT N(t) - k_T T(t)`, `N(0) = N0`, `T(0) = 0`.  This is the
right-hand counterpart of `EXCIMERKIN.IsExcimerSolution`.

右工件接口自身约定下的 ODE 解谓词：`N'(t) = -(Γ p) N(t)`、
`T'(t) = k_PT N(t) - k_T T(t)`、`N(0) = N0`、`T(0) = 0`。它对应左工件的
`EXCIMERKIN.IsExcimerSolution`。 -/
def RightSolution (p : ESIPT.Params) (N0 : ℝ) (N T : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt N (-(ESIPT.Γ p) * N t) t) ∧
  (∀ t : ℝ, HasDerivAt T (p.k_PT * N t - p.k_T * T t) t) ∧
  N 0 = N0 ∧
  T 0 = 0

/-- Left-language translation of the right ESIPT tautomer branch yield:
`formationYield kM kfM = kfM / (kM + kfM)`, the fraction of excited
intermediate that branches into the terminal species.  Under
`bridgePremise p kM kfM kD` it equals `ESIPT.branchYield p`.

右工件 ESIPT 互变异构形分支产率的左语言翻译：
`formationYield kM kfM = kfM / (kM + kfM)`，即激发中间体进入末端物种的分支
比例。在 `bridgePremise p kM kfM kD` 下它等于 `ESIPT.branchYield p`。 -/
def formationYield (kM kfM : ℝ) : ℝ :=
  kfM / EXCIMERKIN.gamma kM kfM

/-- **Primary relation statement.**  Model equivalence between the accepted
TH-000239 (EXCIMERKIN) and TH-000242 (ESIPT) formalizations under the
explicit bridge premise `bridgePremise p kM kfM kD`, and transfer of the
main shared and side-specific results:

1. rate-combination and branch-yield alignment:
   `EXCIMERKIN.gamma kM kfM = ESIPT.Γ p` and
   `formationYield kM kfM = ESIPT.branchYield p`;
2. closed-form trajectory alignment for every `t`:
   `EXCIMERKIN.monomerPopulation N0 kM kfM t = ESIPT.normalPop p N0 t` and
   `EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t = ESIPT.tautomerPop p N0 t`;
3. ODE-predicate equivalence: for all trajectories `NM ND`,
   `EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND ↔ RightSolution p N0 NM ND`;
4. under `Γ p ≠ k_T`, solution uniqueness and existence for the right ODE
   system: every right solution equals the explicit pair
   `(ESIPT.normalPop p N0, ESIPT.tautomerPop p N0)`, and that pair is a
   right solution (the uniqueness statement is inherited from the left
   theorem `EXCIMERKIN.excimer_solution_nondegenerate`);
5. under `Γ p ≠ k_T`, delayed onset of the terminal species: zero initial
   terminal population, initial derivative equal to `N0 * kfM = N0 * p.k_PT > 0`;
6. under `Γ p ≠ k_T`, formation-then-decay of the left excimer trajectory
   transferred from the right ESIPT theorems: strict positivity for `t > 0`,
   convergence to `0` as `t → ∞`, and eventually negative terminal-species
   derivative;
7. under `Γ p ≠ k_T`, the left unique-maximum theorem transfers to the right
   tautomer trajectory: `0 < EXCIMERKIN.excimerPeakTime kM kfM kD`, a unique
   global maximum of `ESIPT.tautomerPop p N0` at that peak time, and zero
   derivative there;
8. under `Γ p ≠ k_T`, the right integrated-branch-yield and emitted-photon
   count theorems transfer to the left trajectories:
   `(∫ kfM * N_M) / N0 = formationYield kM kfM` and, for
   `0 ≤ k_r ≤ p.k_T`, `∫ k_r * N_D = ESIPT.photonCount p N0 k_r`;
9. isotope-style comparison transfers to the left formation yield:
   for positive `kM`, `kfMD < kfMH` implies
   `formationYield kM kfMD < formationYield kM kfMH`;
10. degenerate branch: at `Γ p = k_T`, the left degenerate formula
    `EXCIMERKIN.excimerPopulationDeg N0 kfM (EXCIMERKIN.gamma kM kfM)` equals
    `N0 * p.k_PT * (t * exp(-(Γ p * t)))`, the degenerate limit corresponding
    to the right tautomer species in the right parameter language.

**主关系陈述。** 在显式桥前提 `bridgePremise p kM kfM kD` 下，已接受工件
TH-000239（EXCIMERKIN）与 TH-000242（ESIPT）之间的模型内等价，以及双方共享
结果与各自特有结果的迁移：

1. 速率组合与分支产率对齐：`EXCIMERKIN.gamma kM kfM = ESIPT.Γ p` 且
   `formationYield kM kfM = ESIPT.branchYield p`；
2. 对任意 `t` 的闭式轨迹对齐：
   `EXCIMERKIN.monomerPopulation N0 kM kfM t = ESIPT.normalPop p N0 t` 与
   `EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t = ESIPT.tautomerPop p N0 t`；
3. ODE 谓词等价：对任意轨迹 `NM ND`，
   `EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND ↔ RightSolution p N0 NM ND`；
4. 在 `Γ p ≠ k_T` 下，右 ODE 系统的解唯一性与存在性：任意右解等于显式解对
   `(ESIPT.normalPop p N0, ESIPT.tautomerPop p N0)`，且该显式对确为右解
   （唯一性继承自左定理 `EXCIMERKIN.excimer_solution_nondegenerate`）；
5. 在 `Γ p ≠ k_T` 下，末端物种的延迟形成：初始末端布居为零，初始导数等于
   `N0 * kfM = N0 * p.k_PT > 0`；
6. 在 `Γ p ≠ k_T` 下，由右工件 ESIPT 定理迁移到左激基缔合物轨迹的
   “先形成后衰减”：对 `t > 0` 严格为正、`t → ∞` 时趋于 `0`、且充分大时间处
   末端物种导数严格为负；
7. 在 `Γ p ≠ k_T` 下，左唯一极大值定理迁移到右互变异构形轨迹：
   `0 < EXCIMERKIN.excimerPeakTime kM kfM kD`，`ESIPT.tautomerPop p N0` 在该
   极大值时刻取得唯一全局最大值且该处导数为零；
8. 在 `Γ p ≠ k_T` 下，右工件积分分支产率与发射光子数定理迁移到左轨迹：
   `(∫ kfM * N_M) / N0 = formationYield kM kfM`，且对 `0 ≤ k_r ≤ p.k_T` 有
   `∫ k_r * N_D = ESIPT.photonCount p N0 k_r`；
9. 同位素式比较迁移到左工件的形成产率：对正的 `kM`，`kfMD < kfMH` 蕴含
   `formationYield kM kfMD < formationYield kM kfMH`；
10. 简并分支：在 `Γ p = k_T` 时，左简并公式
    `EXCIMERKIN.excimerPopulationDeg N0 kfM (EXCIMERKIN.gamma kM kfM)` 等于
    `N0 * p.k_PT * (t * exp(-(Γ p * t)))`，即在右参数语言下对应右互变异构形
    物种的简并极限。 -/
def ResultStatement (p : ESIPT.Params) (kM kfM kD N0 : ℝ) : Prop :=
  (EXCIMERKIN.gamma kM kfM = ESIPT.Γ p) ∧
  (formationYield kM kfM = ESIPT.branchYield p) ∧
  (∀ t : ℝ,
    EXCIMERKIN.monomerPopulation N0 kM kfM t = ESIPT.normalPop p N0 t) ∧
  (∀ t : ℝ,
    EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t =
      ESIPT.tautomerPop p N0 t) ∧
  (∀ NM ND : ℝ → ℝ,
    EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND ↔
      RightSolution p N0 NM ND) ∧
  (ESIPT.Γ p ≠ p.k_T →
    ∀ NM ND : ℝ → ℝ, RightSolution p N0 NM ND →
      NM = ESIPT.normalPop p N0 ∧ ND = ESIPT.tautomerPop p N0) ∧
  (ESIPT.Γ p ≠ p.k_T →
    RightSolution p N0 (ESIPT.normalPop p N0) (ESIPT.tautomerPop p N0)) ∧
  (ESIPT.Γ p ≠ p.k_T →
    ESIPT.tautomerPop p N0 0 = 0 ∧
    HasDerivAt (ESIPT.tautomerPop p N0) (N0 * kfM) 0 ∧
    0 < N0 * kfM) ∧
  (ESIPT.Γ p ≠ p.k_T →
    (∀ t : ℝ, 0 < t →
      0 < EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) ∧
    Tendsto (fun t : ℝ =>
        EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) atTop (𝓝 0) ∧
    ∀ᶠ t : ℝ in atTop,
      kfM * EXCIMERKIN.monomerPopulation N0 kM kfM t -
        kD * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t < 0) ∧
  (ESIPT.Γ p ≠ p.k_T →
    0 < EXCIMERKIN.excimerPeakTime kM kfM kD ∧
    EXCIMERKIN.HasUniqueMaximum (ESIPT.tautomerPop p N0)
      (EXCIMERKIN.excimerPeakTime kM kfM kD) ∧
    HasDerivAt (ESIPT.tautomerPop p N0) 0
      (EXCIMERKIN.excimerPeakTime kM kfM kD)) ∧
  (ESIPT.Γ p ≠ p.k_T →
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        kfM * EXCIMERKIN.monomerPopulation N0 kM kfM t) / N0 =
      formationYield kM kfM ∧
    ∀ k_r : ℝ, 0 ≤ k_r → k_r ≤ p.k_T →
      (∫ t : ℝ in Set.Ioi (0 : ℝ),
          k_r * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) =
        ESIPT.photonCount p N0 k_r) ∧
  (∀ kfMD kfMH : ℝ, 0 < kM → 0 < kfMD → kfMD < kfMH →
    formationYield kM kfMD < formationYield kM kfMH) ∧
  (ESIPT.Γ p = p.k_T →
    ∀ t : ℝ,
      EXCIMERKIN.excimerPopulationDeg N0 kfM (EXCIMERKIN.gamma kM kfM) t =
        N0 * p.k_PT * (t * Real.exp (-(ESIPT.Γ p * t))))

end ChemRelation
